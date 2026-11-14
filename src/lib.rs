// Copyright (c) 2024-2026 Mikko Tanner. All rights reserved.
// License: MIT OR Apache-2.0

/*!
Compact timestamps counted from the UNIX epoch (1970-01-01 00:00:00 UTC).

- [`SecondsSinceEpoch`]: whole seconds in a `u64`.
- [`TimeSinceEpoch`]: sub-second precision in an `f64`.

Both convert to and from `SystemTime`, `Instant` and plain numbers, and
`Display` as `YYYY-MM-DD HH:MM:SS` (plus `.mmm` for `TimeSinceEpoch`).
Negative input becomes the epoch, and arithmetic and conversions saturate
at the representable range instead of overflowing or panicking.

For people, both ways:

- [`CivilTime`]: a moment as a calendar reads it, in UTC or at a
  [`UtcOffset`] (the system's own with the `local` feature), before 1970
  too; [`CivilTime::parse`] reads ISO 8601 / RFC 3339.
- [`DateFormat`]: one way of writing a date and a time, built in a `const`.
- [`DurationFormat`]: a length of time (`3m05s`, `12.3s`, `25 min ago`),
  written and read back.

`serde` support for the two timestamp types is a feature, on by default.

```
use std::time::Duration;
use timesince::{SecondsSinceEpoch, TimeSinceEpoch};

let t = SecondsSinceEpoch::new_from(1_262_272_831u64);
assert_eq!(t.to_string(), "2009-12-31 15:20:31");
assert_eq!((t + Duration::from_secs(29)).to_string(), "2009-12-31 15:21:00");
assert_eq!(*(t - Duration::MAX), 0);

let precise = TimeSinceEpoch::new_from(1_262_272_831.123);
assert_eq!(precise.to_string(), "2009-12-31 15:20:31.123");
```
*/

mod civil;
mod error;
mod span;

pub use civil::{CivilTime, DateFormat, Dated, OffsetStyle, TimePart, UtcOffset};
pub use error::ParseError;
pub use span::{DurationFormat, Precision, Spanned, Unit};

#[cfg(feature = "serde")]
use serde::{Deserialize, Serialize};
use std::{
    cmp::Ordering,
    fmt::{self, Display, Formatter},
    hash::{Hash, Hasher},
    ops::{Add, AddAssign, Deref, DerefMut, Sub, SubAssign},
    time::{Duration, Instant, SystemTime},
};

/// The UNIX epoch of 1970-01-01 00:00:00 UTC.
const EPOCH: SystemTime = SystemTime::UNIX_EPOCH;
const SECONDS_IN_DAY: u64 = 86400;
const SECONDS_IN_HOUR: u64 = 3600;

/* Calendar arithmetic in `civil_from_days()` */
/// Days from 0000-03-01, where the proleptic Gregorian eras start, to 1970-01-01.
const DAYS_FROM_0000_03_01_TO_EPOCH: u64 = 719_468;
/// Days in a 400-year Gregorian era.
const DAYS_IN_ERA: u64 = 146_097;
/// Last second (4294967295-12-31 23:59:59) whose year still fits in a `u32`.
const MAX_CALENDAR_SECS: u64 = 135_536_014_634_284_799;

/// A point in time as whole seconds since the UNIX epoch of
/// 1970-01-01 00:00:00 UTC.
///
/// The main motivation for this struct is to halve the storage size needed
/// for storing a time snapshot (16 bytes for common types) to 8 bytes.
/// As sub-second precision is not always needed, this is where this struct
/// comes in handy.
///
/// The implementations facilitate the following conversions between
/// `SecondsSinceEpoch` and other time-related types. The arrows indicate
/// the direction of the conversion:
/// - SSE <--> `std::time::SystemTime`
/// - SSE <--> `std::time::Instant`
/// - SSE <--> `u64`
/// - SSE <--  `u32` (u32 only reaches until 2106. big deal...)
/// - SSE <--  `i64`
/// - SSE <--  `i32` (i32 only reaches until 2038)
/// - SSE <--  `f64`
/// - SSE  --> `TimeSinceEpoch`
///
/// Please note that we discard sub-second precision when converting
/// from `Instant` and `SystemTime`, hence these conversions are lossy.
/// Negative input (including pre-1970 `SystemTime`s) becomes 0, arithmetic
/// saturates at 0 and `u64::MAX`, and conversions to `SystemTime` and
/// `Instant` saturate at what the platform can represent.
#[derive(Debug, Clone, Copy, Hash, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
pub struct SecondsSinceEpoch(u64);

impl SecondsSinceEpoch {
    /// Create a new instance with the current time.
    pub fn new() -> Self {
        Self(seconds_since_epoch())
    }

    /// Create a new instance with the given time in seconds.
    /// `T` can be any type that can be cast into a `u64`.
    pub fn new_from<T: Into<u64>>(secs: T) -> Self {
        Self(secs.into())
    }

    /// Get the value of this time instance. `*self` also works due to Deref.
    pub fn get(&self) -> u64 {
        self.0
    }

    /// Duration elapsed since this point in time; zero if it lies in the future.
    pub fn since(&self) -> Duration {
        Duration::from_secs(seconds_since_epoch().saturating_sub(self.0))
    }

    /// Represent this time instance as a `SystemTime`.
    pub fn as_systemtime(&self) -> SystemTime {
        SystemTime::from(*self)
    }

    /// Represent this time instance as an `Instant`, mapped through the current
    /// wall clock (so the result moves if the system clock is adjusted).
    pub fn as_instant(&self) -> Instant {
        Instant::from(*self)
    }

    /// The current time in whole seconds since the UNIX epoch, as a plain `u64`.
    pub fn now() -> u64 {
        seconds_since_epoch()
    }

    /// `SecondsSinceEpoch` as of 00:00:00 UTC today.
    pub fn today() -> Self {
        let now: u64 = seconds_since_epoch();
        Self(now - (now % SECONDS_IN_DAY))
    }

    /// `SecondsSinceEpoch` at the start of the current hour.
    pub fn this_hour() -> Self {
        let now: u64 = seconds_since_epoch();
        Self(now - (now % SECONDS_IN_HOUR))
    }
}

/* --------------------------------- */

/// Same as `new()`: the current time, not the epoch.
impl Default for SecondsSinceEpoch {
    fn default() -> Self {
        Self::new()
    }
}

impl AsRef<u64> for SecondsSinceEpoch {
    fn as_ref(&self) -> &u64 {
        &self.0
    }
}

// impl Deref to allow read access to the inner u64 value.
impl Deref for SecondsSinceEpoch {
    type Target = u64;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

// Mutable Deref to allow write access to the inner u64 value.
impl DerefMut for SecondsSinceEpoch {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

/* --------------------------------- */

impl Add for SecondsSinceEpoch {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        Self(self.0.saturating_add(rhs.0))
    }
}

impl Sub for SecondsSinceEpoch {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        Self(self.0.saturating_sub(rhs.0))
    }
}

impl Add<Duration> for SecondsSinceEpoch {
    type Output = Self;

    fn add(self, rhs: Duration) -> Self {
        Self(self.0.saturating_add(rhs.as_secs()))
    }
}

impl Sub<Duration> for SecondsSinceEpoch {
    type Output = Self;

    fn sub(self, rhs: Duration) -> Self {
        Self(self.0.saturating_sub(rhs.as_secs()))
    }
}

impl<T: IntoDuration> Add<T> for SecondsSinceEpoch {
    type Output = Self;

    fn add(self, rhs: T) -> Self {
        Self(self.0.saturating_add(rhs.into_duration().as_secs()))
    }
}

impl<T: IntoDuration> Sub<T> for SecondsSinceEpoch {
    type Output = Self;

    fn sub(self, rhs: T) -> Self {
        Self(self.0.saturating_sub(rhs.into_duration().as_secs()))
    }
}

/* --------------------------------- */

impl<T> AddAssign<T> for SecondsSinceEpoch
where
    u64: From<T>,
{
    fn add_assign(&mut self, rhs: T) {
        self.0 = self.0.saturating_add(u64::from(rhs));
    }
}

impl<T> SubAssign<T> for SecondsSinceEpoch
where
    u64: From<T>,
{
    fn sub_assign(&mut self, rhs: T) {
        self.0 = self.0.saturating_sub(u64::from(rhs));
    }
}

/* --------------------------------- */

// Implement `From` for converting `u64` into `SecondsSinceEpoch`.
impl From<u64> for SecondsSinceEpoch {
    fn from(v: u64) -> Self {
        Self(v)
    }
}

// Implement `From` for converting `SecondsSinceEpoch` into `u64`.
impl From<SecondsSinceEpoch> for u64 {
    fn from(v: SecondsSinceEpoch) -> u64 {
        *v
    }
}

// Implement `From` for converting `u32` into `SecondsSinceEpoch`.
impl From<u32> for SecondsSinceEpoch {
    fn from(v: u32) -> Self {
        Self(v.into())
    }
}

// Implement `From` for converting `i64` into `SecondsSinceEpoch`.
// Negative values are converted to 0.
impl From<i64> for SecondsSinceEpoch {
    fn from(v: i64) -> Self {
        Self(match v {
            v if v < 0 => 0,
            v => v as u64,
        })
    }
}

// Implement `From` for converting `i32` into `SecondsSinceEpoch`.
// Negative values are converted to 0.
impl From<i32> for SecondsSinceEpoch {
    fn from(v: i32) -> Self {
        Self(match v {
            v if v < 0 => 0,
            v => v as u64,
        })
    }
}

// Implement `From` for converting `f64` into `SecondsSinceEpoch`.
// Negative values are converted to 0.
impl From<f64> for SecondsSinceEpoch {
    fn from(v: f64) -> Self {
        Self(match v {
            v if v < 0.0 => 0,
            v => v as u64,
        })
    }
}

/* --------------------------------- */

// Implement `From` for converting `SecondsSinceEpoch` into `SystemTime`.
// Saturates at the latest time the platform can represent.
impl From<SecondsSinceEpoch> for SystemTime {
    fn from(v: SecondsSinceEpoch) -> SystemTime {
        saturating_offset(EPOCH, Duration::from_secs(*v), SystemTime::checked_add)
    }
}

// Implement `From` for converting `SystemTime` into `SecondsSinceEpoch`.
// This conversion is lossy, as we lose sub-second precision. Pre-epoch times become 0.
impl From<SystemTime> for SecondsSinceEpoch {
    fn from(v: SystemTime) -> SecondsSinceEpoch {
        SecondsSinceEpoch(since_epoch(v).as_secs())
    }
}

/* --------------------------------- */

// Implement `From` for converting `SecondsSinceEpoch` into `Instant`.
// Future timestamps map to future `Instant`s; saturates where the platform can't go.
impl From<SecondsSinceEpoch> for Instant {
    fn from(v: SecondsSinceEpoch) -> Instant {
        instant_at(Duration::from_secs(*v))
    }
}

// Implement `From` for converting `Instant` into `SecondsSinceEpoch`.
// This conversion is lossy, as we lose sub-second precision.
impl From<Instant> for SecondsSinceEpoch {
    fn from(v: Instant) -> SecondsSinceEpoch {
        SecondsSinceEpoch(instant_since_epoch(v).as_secs())
    }
}

/* --------------------------------- */

/// Formats as `YYYY-MM-DD HH:MM:SS` (UTC).
impl Display for SecondsSinceEpoch {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        let (y, m, d, hour, min, sec) = year_month_day_h_m_s(self.0);
        write!(f, "{y}-{:02}-{:02} {:02}:{:02}:{:02}", m, d, hour, min, sec)
    }
}

/* ######################################################################### */

/// A point in time as seconds since the UNIX epoch of
/// 1970-01-01 00:00:00 UTC.
///
/// This is a version of `SecondsSinceEpoch` with sub-second precision,
/// with the inner value being a `f64` instead of a `u64`. At present-day
/// values the `f64` resolves about 0.24 µs.
///
/// Negative values and NaN are clamped to 0.0 on every path except
/// `DerefMut`, which writes the raw value.
#[derive(Debug, Clone, Copy)]
#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
#[cfg_attr(feature = "serde", serde(from = "RawTimeSinceEpoch"))]
pub struct TimeSinceEpoch(f64);

/// Wire shape of `TimeSinceEpoch`; deserializing through it applies the clamping.
#[cfg(feature = "serde")]
#[derive(Deserialize)]
#[serde(rename = "TimeSinceEpoch")]
struct RawTimeSinceEpoch(f64);

impl TimeSinceEpoch {
    /// Create a new instance with the current time.
    pub fn new() -> Self {
        Self(seconds_since_epoch_f64())
    }

    /// Create a new instance with the given time in seconds.
    /// `T` can be any type that can be cast into a `f64`. Negative values become 0.0.
    pub fn new_from<T: Into<f64>>(secs: T) -> Self {
        Self::from(secs.into())
    }

    /// Get the value of this time instance. `*self` also works due to Deref.
    pub fn get(&self) -> f64 {
        self.0
    }

    /// Duration elapsed since this point in time; zero if it lies in the future.
    pub fn since(&self) -> Duration {
        duration_from_secs_f64(seconds_since_epoch_f64() - self.0)
    }

    /// Represent this time instance as a `SystemTime`.
    pub fn as_systemtime(&self) -> SystemTime {
        SystemTime::from(*self)
    }

    /// Represent this time instance as an `Instant`, mapped through the current
    /// wall clock (so the result moves if the system clock is adjusted).
    pub fn as_instant(&self) -> Instant {
        Instant::from(*self)
    }

    /// The current time in seconds since the UNIX epoch, as a plain `f64`.
    pub fn now() -> f64 {
        seconds_since_epoch_f64()
    }

    /// `TimeSinceEpoch` as of 00:00:00 UTC today.
    pub fn today() -> Self {
        let now: u64 = seconds_since_epoch();
        let midnight: u64 = now - (now % SECONDS_IN_DAY);
        Self(midnight as f64)
    }

    /// `TimeSinceEpoch` at the start of the current hour.
    pub fn this_hour() -> Self {
        let now: u64 = seconds_since_epoch();
        let start_of_hour: u64 = now - (now % SECONDS_IN_HOUR);
        Self(start_of_hour as f64)
    }
}

/* --------------------------------- */

/// Same as `new()`: the current time, not the epoch.
impl Default for TimeSinceEpoch {
    fn default() -> Self {
        Self::new()
    }
}

impl AsRef<f64> for TimeSinceEpoch {
    fn as_ref(&self) -> &f64 {
        &self.0
    }
}

// impl Deref to allow read access to the inner f64 value.
impl Deref for TimeSinceEpoch {
    type Target = f64;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

// Mutable Deref to allow write access to the inner f64 value.
impl DerefMut for TimeSinceEpoch {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

/* --------------------------------- */

/**
Ordering, equality and hashing all work on the IEEE 754 bit pattern
(`f64::total_cmp` and `f64::to_bits`), so they agree with each other even
for NaN and -0.0, as the `Ord`, `Eq` and `Hash` contracts require.
*/
impl Hash for TimeSinceEpoch {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.to_bits().hash(state);
    }
}

impl Ord for TimeSinceEpoch {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.total_cmp(&other.0)
    }
}

impl PartialOrd for TimeSinceEpoch {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for TimeSinceEpoch {
    fn eq(&self, other: &Self) -> bool {
        self.0.to_bits() == other.0.to_bits()
    }
}

impl Eq for TimeSinceEpoch {}

/* --------------------------------- */

impl Add for TimeSinceEpoch {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        Self(self.0 + rhs.0)
    }
}

impl Sub for TimeSinceEpoch {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        Self(non_negative(self.0 - rhs.0))
    }
}

impl Add<Duration> for TimeSinceEpoch {
    type Output = Self;

    fn add(self, rhs: Duration) -> Self {
        Self(self.0 + rhs.as_secs_f64())
    }
}

impl Sub<Duration> for TimeSinceEpoch {
    type Output = Self;

    fn sub(self, rhs: Duration) -> Self {
        Self(non_negative(self.0 - rhs.as_secs_f64()))
    }
}

impl<T: IntoDuration> Add<T> for TimeSinceEpoch {
    type Output = Self;

    fn add(self, rhs: T) -> Self {
        Self(self.0 + rhs.into_secs_f64())
    }
}

impl<T: IntoDuration> Sub<T> for TimeSinceEpoch {
    type Output = Self;

    fn sub(self, rhs: T) -> Self {
        Self(non_negative(self.0 - rhs.into_secs_f64()))
    }
}

/* --------------------------------- */

// Like `+` and `-` (via `IntoDuration`), the right-hand side is a duration:
// negative values count as 0.
impl<T> AddAssign<T> for TimeSinceEpoch
where
    f64: From<T>,
{
    fn add_assign(&mut self, rhs: T) {
        self.0 += non_negative(f64::from(rhs));
    }
}

impl<T> SubAssign<T> for TimeSinceEpoch
where
    f64: From<T>,
{
    fn sub_assign(&mut self, rhs: T) {
        self.0 = non_negative(self.0 - non_negative(f64::from(rhs)));
    }
}

/* --------------------------------- */

// Implement `From` for converting `f64` into `TimeSinceEpoch`.
// Negative values, -0.0 and NaN are converted to 0.0.
impl From<f64> for TimeSinceEpoch {
    fn from(v: f64) -> Self {
        Self(non_negative(v))
    }
}

#[cfg(feature = "serde")]
impl From<RawTimeSinceEpoch> for TimeSinceEpoch {
    fn from(v: RawTimeSinceEpoch) -> Self {
        Self::from(v.0)
    }
}

// Implement `From` for converting `TimeSinceEpoch` into `f64`.
impl From<TimeSinceEpoch> for f64 {
    fn from(v: TimeSinceEpoch) -> f64 {
        *v
    }
}

// Implement `From` for converting `u32` into `TimeSinceEpoch`.
impl From<u32> for TimeSinceEpoch {
    fn from(v: u32) -> Self {
        Self(v.into())
    }
}

// Implement `From` for converting `i64` into `TimeSinceEpoch`.
// Negative values are converted to 0.0.
impl From<i64> for TimeSinceEpoch {
    fn from(v: i64) -> Self {
        Self(match v {
            v if v < 0 => 0.0,
            v => v as f64,
        })
    }
}

// Implement `From` for converting `i32` into `TimeSinceEpoch`.
// Negative values are converted to 0.0.
impl From<i32> for TimeSinceEpoch {
    fn from(v: i32) -> Self {
        Self(match v {
            v if v < 0 => 0.0,
            v => v.into(),
        })
    }
}

// Implement `From` for converting `u64` into `TimeSinceEpoch`.
impl From<u64> for TimeSinceEpoch {
    fn from(v: u64) -> Self {
        Self(v as f64)
    }
}

// Implement `From` for converting `SecondsSinceEpoch` into `TimeSinceEpoch`.
impl From<SecondsSinceEpoch> for TimeSinceEpoch {
    fn from(v: SecondsSinceEpoch) -> TimeSinceEpoch {
        TimeSinceEpoch::from(*v as f64)
    }
}

/* --------------------------------- */

// Implement `From` for converting `TimeSinceEpoch` into `SystemTime`.
// Saturates at the latest time the platform can represent.
impl From<TimeSinceEpoch> for SystemTime {
    fn from(v: TimeSinceEpoch) -> SystemTime {
        saturating_offset(EPOCH, duration_from_secs_f64(*v), SystemTime::checked_add)
    }
}

// Implement `From` for converting `SystemTime` into `TimeSinceEpoch`.
// Pre-epoch times become 0.0.
impl From<SystemTime> for TimeSinceEpoch {
    fn from(v: SystemTime) -> TimeSinceEpoch {
        TimeSinceEpoch(since_epoch(v).as_secs_f64())
    }
}

/* --------------------------------- */

// Implement `From` for converting `TimeSinceEpoch` into `Instant`.
// Future timestamps map to future `Instant`s; saturates where the platform can't go.
impl From<TimeSinceEpoch> for Instant {
    fn from(v: TimeSinceEpoch) -> Instant {
        instant_at(duration_from_secs_f64(*v))
    }
}

// Implement `From` for converting `Instant` into `TimeSinceEpoch`.
impl From<Instant> for TimeSinceEpoch {
    fn from(v: Instant) -> TimeSinceEpoch {
        TimeSinceEpoch(instant_since_epoch(v).as_secs_f64())
    }
}

/* --------------------------------- */

/// Formats as `YYYY-MM-DD HH:MM:SS.mmm` (UTC), milliseconds truncated.
impl Display for TimeSinceEpoch {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        /*
        Round to whole microseconds before truncating to milliseconds. That
        absorbs the f64 representation error (~0.24 µs at present-day values),
        so `.123` stored as `.1229999` still prints as `.123`, and a value a hair
        below the next second carries into it instead of printing `.1000`.
        */
        let whole: f64 = self.0.trunc();
        let micros: u32 = ((self.0 - whole) * 1e6).round() as u32; // 0..=1_000_000
        let secs: u64 = whole as u64 + u64::from(micros / 1_000_000);
        let (y, m, d, hour, min, sec) = year_month_day_h_m_s(secs);
        let millis: u32 = micros % 1_000_000 / 1_000;
        write!(f, "{y}-{:02}-{:02} {:02}:{:02}:{:02}.{:03}", m, d, hour, min, sec, millis)
    }
}

/* ######################################################################### */

/// A trait for converting types into `Duration`. Negative values and NaN
/// become zero; floats too large for a `Duration` saturate at `Duration::MAX`.
trait IntoDuration {
    fn into_duration(self) -> Duration;

    /// The same clamped value as plain seconds, skipping the `Duration` round trip
    /// (and with it the nanosecond rounding and the `Duration::MAX` cap).
    fn into_secs_f64(self) -> f64;
}

impl IntoDuration for u64 {
    fn into_duration(self) -> Duration {
        Duration::from_secs(self)
    }

    fn into_secs_f64(self) -> f64 {
        self as f64
    }
}

impl IntoDuration for u32 {
    fn into_duration(self) -> Duration {
        Duration::from_secs(self.into())
    }

    fn into_secs_f64(self) -> f64 {
        self.into()
    }
}

impl IntoDuration for i64 {
    fn into_duration(self) -> Duration {
        Duration::from_secs(match self {
            v if v < 0 => 0,
            v => v as u64,
        })
    }

    fn into_secs_f64(self) -> f64 {
        non_negative(self as f64)
    }
}

impl IntoDuration for i32 {
    fn into_duration(self) -> Duration {
        Duration::from_secs(match self {
            v if v < 0 => 0,
            v => v as u64,
        })
    }

    fn into_secs_f64(self) -> f64 {
        non_negative(self.into())
    }
}

impl IntoDuration for f64 {
    fn into_duration(self) -> Duration {
        duration_from_secs_f64(self)
    }

    fn into_secs_f64(self) -> f64 {
        non_negative(self)
    }
}

impl IntoDuration for f32 {
    fn into_duration(self) -> Duration {
        duration_from_secs_f64(self.into())
    }

    fn into_secs_f64(self) -> f64 {
        non_negative(self.into())
    }
}

/* ######################################################################### */

/// Return the `Duration` since the UNIX epoch (zero if the clock is set before it).
#[inline]
pub fn time_since_epoch() -> Duration {
    since_epoch(SystemTime::now())
}

/// `Duration` from the UNIX epoch to `t`; zero for times before the epoch.
#[inline]
fn since_epoch(t: SystemTime) -> Duration {
    t.duration_since(EPOCH).unwrap_or_default()
}

/// Return the current time in seconds since the UNIX epoch.
#[inline]
fn seconds_since_epoch() -> u64 {
    time_since_epoch().as_secs()
}

/// Return the current time in seconds since the UNIX epoch with sub-second precision.
#[inline]
fn seconds_since_epoch_f64() -> f64 {
    time_since_epoch().as_secs_f64()
}

/// Saturating `Duration::from_secs_f64()`: negative values and NaN become
/// zero, values too large for a `Duration` become `Duration::MAX`.
fn duration_from_secs_f64(secs: f64) -> Duration {
    match Duration::try_from_secs_f64(secs) {
        Ok(d) => d,
        Err(_) if secs > 0.0 => Duration::MAX,
        Err(_) => Duration::ZERO,
    }
}

/// Clamp to a valid `TimeSinceEpoch` value: negative, -0.0 and NaN become 0.0.
#[inline]
fn non_negative(secs: f64) -> f64 {
    if secs > 0.0 { secs } else { 0.0 }
}

/**
`op(base, offset)` for a checked `Instant` / `SystemTime` add or sub. When the
platform can't represent the result, saturate at the furthest whole-second
offset in that direction that it can.
*/
fn saturating_offset<T: Copy>(base: T, offset: Duration, op: fn(&T, Duration) -> Option<T>) -> T {
    if let Some(t) = op(&base, offset) {
        return t;
    }
    // binary search for the largest offset that fits; `lo` always does (0 is `base` itself)
    let (mut lo, mut hi): (u64, u64) = (0, offset.as_secs());
    while lo < hi {
        let mid: u64 = lo + (hi - lo).div_ceil(2);
        match op(&base, Duration::from_secs(mid)) {
            Some(_) => lo = mid,
            None => hi = mid - 1,
        }
    }
    op(&base, Duration::from_secs(lo)).unwrap_or(base)
}

/// The `Instant` at which the wall clock reads `target` (time since the epoch).
fn instant_at(target: Duration) -> Instant {
    let (now, wall): (Instant, Duration) = (Instant::now(), time_since_epoch());
    match target.checked_sub(wall) {
        Some(ahead) => saturating_offset(now, ahead, Instant::checked_add),
        None => saturating_offset(now, wall - target, Instant::checked_sub),
    }
}

/// What the wall clock reads (as time since the epoch) at `t`; may lie in the future.
fn instant_since_epoch(t: Instant) -> Duration {
    let (now, wall): (Instant, Duration) = (Instant::now(), time_since_epoch());
    match t.checked_duration_since(now) {
        Some(ahead) => wall.saturating_add(ahead),
        None => wall.saturating_sub(now.duration_since(t)),
    }
}

/* ######################################################################### */

/**
Get the UTC year, month, day, hour, minute and second from seconds since the
UNIX epoch. Takes leap years into account. Times past the end of year
`u32::MAX` saturate at 4294967295-12-31 23:59:59.
*/
pub fn year_month_day_h_m_s(seconds: u64) -> (u32, u32, u32, u32, u32, u32) {
    let seconds: u64 = seconds.min(MAX_CALENDAR_SECS);
    let (year, month, day) = civil_from_days(seconds / SECONDS_IN_DAY);
    let leftover: u64 = seconds % SECONDS_IN_DAY;
    let hour: u32 = (leftover / SECONDS_IN_HOUR) as u32;
    let minute: u32 = (leftover % SECONDS_IN_HOUR / 60) as u32;
    (year, month, day, hour, minute, (leftover % 60) as u32)
}

/**
(year, month, day) of a day count since 1970-01-01, in constant time. This is
Howard Hinnant's `civil_from_days()` (<https://howardhinnant.github.io/date_algorithms.html>)
for non-negative days: it counts in 400-year eras of years that start on March 1st,
which moves the leap day to the end of the year.
*/
fn civil_from_days(days: u64) -> (u32, u32, u32) {
    let z: u64 = days + DAYS_FROM_0000_03_01_TO_EPOCH;
    let era: u64 = z / DAYS_IN_ERA;
    let doe: u64 = z % DAYS_IN_ERA; // day of era, [0, 146096]
    let yoe: u64 = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365; // year of era, [0, 399]
    let doy: u64 = doe - (365 * yoe + yoe / 4 - yoe / 100); // day of March-based year, [0, 365]
    let mp: u64 = (5 * doy + 2) / 153; // March-based month, [0, 11]
    let day: u32 = (doy - (153 * mp + 2) / 5 + 1) as u32;
    let month: u32 = (if mp < 10 { mp + 3 } else { mp - 9 }) as u32;
    let year: u64 = era * 400 + yoe + u64::from(month <= 2);
    (year as u32, month, day)
}

/// Check if a given year is a leap year.
#[inline]
fn is_leap_year(year: u32) -> bool {
    year.is_multiple_of(4) && (!year.is_multiple_of(100) || year.is_multiple_of(400))
}

/// Get the number of days in a month, taking leap years into account.
/// `month` is 1-based; values outside 1..=12 return 31.
#[inline]
pub fn days_in_month(year: u32, month: u32) -> u32 {
    match month {
        2 => {
            if is_leap_year(year) {
                29
            } else {
                28
            }
        }
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

/* ######################################################################### */

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        collections::BTreeSet,
        hash::{BuildHasher, RandomState},
        time::{Duration, SystemTime},
    };

    /// 2009-12-31 15:20:31 UTC
    const TEST_TIME: u64 = 1_262_272_831;

    /*
    Tests that read the clock bracket the call with readings taken before and
    after it, so a second, hour or day rolling over in between can't fail them.
    */

    #[test]
    fn test_new() {
        let before: u64 = seconds_since_epoch();
        let new: SecondsSinceEpoch = SecondsSinceEpoch::new();
        let after: u64 = seconds_since_epoch();
        assert!((before..=after).contains(&new.get()), "{new:?} not in {before}..={after}");
    }

    #[test]
    fn test_new_from() {
        let seconds: u32 = TEST_TIME as u32;
        let sse_from: SecondsSinceEpoch = SecondsSinceEpoch::new_from(seconds);
        assert_eq!(sse_from.get(), u64::from(seconds));
    }

    #[test]
    fn test_since() {
        let past_sse: SecondsSinceEpoch = SecondsSinceEpoch::new_from(TEST_TIME);
        let before: u64 = seconds_since_epoch() - TEST_TIME;
        let elapsed: Duration = past_sse.since();
        let after: u64 = seconds_since_epoch() - TEST_TIME;
        assert_eq!(elapsed.subsec_nanos(), 0, "Whole seconds expected: {elapsed:?}");
        let secs: u64 = elapsed.as_secs();
        assert!((before..=after).contains(&secs), "{secs} not in {before}..={after}");
    }

    #[test]
    fn test_as_systemtime() {
        let sse: SecondsSinceEpoch = SecondsSinceEpoch::new_from(TEST_TIME);
        let system_time: SystemTime = sse.into();
        let expected: SystemTime = EPOCH + Duration::from_secs(TEST_TIME);
        assert_eq!(system_time, expected);
    }

    /// Uses a recent time: an `Instant` before boot isn't representable everywhere.
    #[test]
    fn test_as_instant() {
        let then: u64 = seconds_since_epoch() - 60;
        let sse_to_instant: Instant = SecondsSinceEpoch::new_from(then).into();
        let expected: Duration = time_since_epoch() - Duration::from_secs(then);
        let elapsed: Duration = sse_to_instant.elapsed();
        let err: Duration = elapsed.max(expected) - elapsed.min(expected);
        assert!(err < Duration::from_millis(100), "Off by {err:?}");
    }

    #[test]
    fn test_now() {
        let before: u64 = seconds_since_epoch();
        let now: u64 = SecondsSinceEpoch::now();
        let after: u64 = seconds_since_epoch();
        assert!((before..=after).contains(&now), "{now} not in {before}..={after}");
    }

    #[test]
    fn test_add_u32() {
        let sse: SecondsSinceEpoch = SecondsSinceEpoch::new_from(TEST_TIME as u32);
        let new_time: SecondsSinceEpoch = sse + SECONDS_IN_HOUR as u32;
        assert_eq!(*new_time, TEST_TIME + SECONDS_IN_HOUR);
    }

    #[test]
    fn test_sub_u32() {
        let sse: SecondsSinceEpoch = SecondsSinceEpoch::new_from(TEST_TIME as u32);
        let new_time: SecondsSinceEpoch = sse - SECONDS_IN_HOUR as u32;
        assert_eq!(*new_time, TEST_TIME - SECONDS_IN_HOUR);
    }

    #[test]
    fn test_add_duration() {
        let sse: SecondsSinceEpoch = SecondsSinceEpoch::new_from(TEST_TIME);
        let new_time: SecondsSinceEpoch = sse + Duration::from_secs(SECONDS_IN_DAY);
        assert_eq!(*new_time, TEST_TIME + SECONDS_IN_DAY);
    }

    #[test]
    fn test_sub_duration() {
        let sse: SecondsSinceEpoch = SecondsSinceEpoch::new_from(TEST_TIME);
        let new_time: SecondsSinceEpoch = sse - Duration::from_secs(SECONDS_IN_DAY);
        assert_eq!(*new_time, TEST_TIME - SECONDS_IN_DAY);
    }

    #[test]
    fn test_add_assign_u16() {
        let mut sse: SecondsSinceEpoch = SecondsSinceEpoch::new_from(TEST_TIME);
        sse += SECONDS_IN_HOUR as u16;
        assert_eq!(*sse, TEST_TIME + SECONDS_IN_HOUR);
    }

    #[test]
    fn test_sub_assign_u32() {
        let mut sse: SecondsSinceEpoch = SecondsSinceEpoch::new_from(TEST_TIME);
        sse -= SECONDS_IN_DAY as u32;
        assert_eq!(*sse, TEST_TIME - SECONDS_IN_DAY);
    }

    #[test]
    fn test_sse_today() {
        let midnight = |now: u64| -> u64 {
            let (_, _, _, h, m, s) = year_month_day_h_m_s(now);
            now - (u64::from(h) * SECONDS_IN_HOUR + u64::from(m * 60 + s))
        };
        let before: u64 = seconds_since_epoch();
        let today: SecondsSinceEpoch = SecondsSinceEpoch::today();
        let after: u64 = seconds_since_epoch();
        let expected: [u64; 2] = [midnight(before), midnight(after)];
        assert!(
            expected.contains(&today.get()),
            "Today mismatch: {} not in [{}, {}]",
            today,
            SecondsSinceEpoch::from(expected[0]),
            SecondsSinceEpoch::from(expected[1])
        );
    }

    #[test]
    fn test_sse_this_hour() {
        let top_of_hour = |now: u64| -> u64 {
            let (_, _, _, _, m, s) = year_month_day_h_m_s(now);
            now - u64::from(m * 60 + s)
        };
        let before: u64 = seconds_since_epoch();
        let hour: SecondsSinceEpoch = SecondsSinceEpoch::this_hour();
        let after: u64 = seconds_since_epoch();
        let expected: [u64; 2] = [top_of_hour(before), top_of_hour(after)];
        assert!(
            expected.contains(&hour.get()),
            "This hour mismatch: {} not in [{}, {}]",
            hour,
            SecondsSinceEpoch::from(expected[0]),
            SecondsSinceEpoch::from(expected[1])
        );
    }

    #[test]
    fn test_sse_display() {
        let sse: SecondsSinceEpoch = SecondsSinceEpoch::new_from(TEST_TIME);
        let formatted: String = format!("{}", sse);
        assert_eq!(formatted, "2009-12-31 15:20:31");
    }

    #[test]
    fn test_tse_display() {
        let mut tse: TimeSinceEpoch = TimeSinceEpoch::new_from(TEST_TIME as f64);
        tse += 0.123;
        let formatted: String = format!("{}", tse);
        assert_eq!(formatted, "2009-12-31 15:20:31.123");
        tse += 0.4567; // 0.5797
        let formatted: String = format!("{}", tse);
        assert_eq!(formatted, "2009-12-31 15:20:31.579");
        tse += 0.4197; // 0.9994
        let formatted: String = format!("{}", tse);
        assert_eq!(formatted, "2009-12-31 15:20:31.999");
        tse -= 0.998; // 0.0014
        let formatted: String = format!("{}", tse);
        assert_eq!(formatted, "2009-12-31 15:20:31.001");
    }

    #[test]
    fn test_tse_display_carry() {
        let base: f64 = TEST_TIME as f64;
        // a hair below the next second carries into it instead of printing ".1000"
        assert_eq!(TimeSinceEpoch::from(base + 0.9999997).to_string(), "2009-12-31 15:20:32.000");
        assert_eq!(TimeSinceEpoch::from(base + 0.9996).to_string(), "2009-12-31 15:20:31.999");
        // the carry ripples through every field: 2009-12-31 23:59:59.9999997
        let eoy: TimeSinceEpoch = TimeSinceEpoch::from(1_262_303_999.9999997);
        assert_eq!(eoy.to_string(), "2010-01-01 00:00:00.000");
    }

    #[test]
    fn test_year_month_day_h_m_s() {
        let (year, month, day, hour, minute, second) = year_month_day_h_m_s(TEST_TIME);
        assert_eq!(year, 2009, "Year mismatch");
        assert_eq!(month, 12, "Month mismatch");
        assert_eq!(day, 31, "Day mismatch");
        assert_eq!(hour, 15, "Hour mismatch");
        assert_eq!(minute, 20, "Minute mismatch");
        assert_eq!(second, 31, "Second mismatch");
        // 2999-12-31 23:59:59 UTC
        let future: u64 = 32_503_679_999;
        let (year, month, day, hour, minute, second) = year_month_day_h_m_s(future);
        assert_eq!(year, 2999, "Year mismatch (2999-12-31)");
        assert_eq!(month, 12, "Month mismatch (2999-12-31)");
        assert_eq!(day, 31, "Day mismatch (2999-12-31)");
        assert_eq!(hour, 23, "Hour mismatch (2999-12-31)");
        assert_eq!(minute, 59, "Minute mismatch (2999-12-31)");
        assert_eq!(second, 59, "Second mismatch (2999-12-31)");
    }

    /// Test `days_in_month()` against a known set of values.
    #[test]
    fn test_days_in_month() {
        let data = [
            (1604, 2, 29),
            (1632, 2, 29),
            (1776, 2, 29),
            (1900, 2, 28),
            (1970, 1, 31),
            (1970, 2, 28),
            (1970, 3, 31),
            (1970, 4, 30),
            (1970, 5, 31),
            (1970, 6, 30),
            (1970, 7, 31),
            (1970, 8, 31),
            (1970, 9, 30),
            (1970, 10, 31),
            (1970, 11, 30),
            (1970, 12, 31),
            (1972, 2, 29),
            (2000, 2, 29),
            (2015, 2, 28),
            (2016, 2, 29),
            (2019, 2, 28),
            (2020, 2, 29),
            (2023, 2, 28),
            (2024, 2, 29),
            (2027, 2, 28),
            (2028, 2, 29),
            (2100, 2, 28),
            (2348, 2, 29),
            (2404, 2, 29),
        ];

        for (year, month, expected) in data.iter() {
            #[rustfmt::skip]
            assert_eq!(days_in_month(*year, *month), *expected, "Mismatch for {}-{:02}", year, month);
        }
    }

    /// Walk the calendar a day at a time from 1970-01-01 (to year ~10183) as an oracle.
    #[test]
    fn test_civil_from_days_walk() {
        let (mut y, mut m, mut d): (u32, u32, u32) = (1970, 1, 1);
        for days in 0..3_000_000u64 {
            assert_eq!(civil_from_days(days), (y, m, d), "Mismatch at day {days}");
            d += 1;
            if d > days_in_month(y, m) {
                (m, d) = (m + 1, 1);
                if m > 12 {
                    (y, m) = (y + 1, 1);
                }
            }
        }
    }

    #[test]
    fn test_year_month_day_h_m_s_saturates() {
        let last: (u32, u32, u32, u32, u32, u32) = (u32::MAX, 12, 31, 23, 59, 59);
        assert_eq!(year_month_day_h_m_s(MAX_CALENDAR_SECS), last);
        assert_eq!(year_month_day_h_m_s(MAX_CALENDAR_SECS + 1), last);
        assert_eq!(year_month_day_h_m_s(u64::MAX), last);
        assert_eq!(SecondsSinceEpoch::from(u64::MAX).to_string(), "4294967295-12-31 23:59:59");
    }

    /// NaN can still be written in through `DerefMut`; ordering must stay total.
    #[test]
    fn test_tse_total_order() {
        let mut nan: TimeSinceEpoch = TimeSinceEpoch::from(0.0);
        *nan = f64::NAN;
        let one: TimeSinceEpoch = TimeSinceEpoch::from(1.0);
        let two: TimeSinceEpoch = TimeSinceEpoch::from(2.0);
        let same: TimeSinceEpoch = nan;
        assert_eq!(nan, same, "Eq must be reflexive, NaN included");
        assert_eq!(one.partial_cmp(&nan), Some(one.cmp(&nan)));
        assert_eq!(one.cmp(&nan), Ordering::Less);
        assert_eq!(nan.cmp(&two), Ordering::Greater);

        #[rustfmt::skip]
        let mut v: Vec<TimeSinceEpoch> = (0..64)
            .map(|i| if i % 3 == 0 { nan } else { TimeSinceEpoch::from((i * 7919 % 97) as f64) })
            .collect();
        v.sort();
        assert!(v.windows(2).all(|w| w[0] <= w[1]), "Sort order broken: {v:?}");

        let set: BTreeSet<TimeSinceEpoch> = [one, nan, two].into_iter().collect();
        assert_eq!(set.len(), 3, "BTreeSet lost an element: {set:?}");
    }

    #[test]
    fn test_tse_eq_hash_consistent() {
        let hasher: RandomState = RandomState::new();
        let pos: TimeSinceEpoch = TimeSinceEpoch::from(0.0);
        let mut neg: TimeSinceEpoch = TimeSinceEpoch::from(0.0);
        *neg = -0.0;
        assert_eq!(pos == neg, hasher.hash_one(pos) == hasher.hash_one(neg));
    }

    #[test]
    fn test_since_future_is_zero() {
        let ahead: u64 = seconds_since_epoch() + 3600;
        assert_eq!(SecondsSinceEpoch::from(ahead).since(), Duration::ZERO);
        assert_eq!(SecondsSinceEpoch::from(u64::MAX).since(), Duration::ZERO);
        assert_eq!(TimeSinceEpoch::from(ahead).since(), Duration::ZERO);
        let mut nan: TimeSinceEpoch = TimeSinceEpoch::from(0.0);
        *nan = f64::NAN;
        assert_eq!(nan.since(), Duration::ZERO);
    }

    #[test]
    fn test_duration_from_secs_f64() {
        assert_eq!(duration_from_secs_f64(1.5), Duration::from_millis(1500));
        assert_eq!(duration_from_secs_f64(-1.0), Duration::ZERO);
        assert_eq!(duration_from_secs_f64(f64::NAN), Duration::ZERO);
        assert_eq!(duration_from_secs_f64(f64::NEG_INFINITY), Duration::ZERO);
        assert_eq!(duration_from_secs_f64(f64::INFINITY), Duration::MAX);
        assert_eq!(duration_from_secs_f64(1e300), Duration::MAX);
    }

    #[test]
    fn test_from_pre_epoch_systemtime() {
        let before: SystemTime = EPOCH - Duration::from_secs(1);
        assert_eq!(*SecondsSinceEpoch::from(before), 0);
        assert_eq!(*TimeSinceEpoch::from(before), 0.0);
    }

    #[test]
    fn test_tse_stays_non_negative() {
        assert_eq!(*TimeSinceEpoch::new_from(-5i32), 0.0);
        assert_eq!(*TimeSinceEpoch::new_from(-5.0), 0.0);
        assert_eq!(*TimeSinceEpoch::from(f64::NAN), 0.0);
        assert_eq!(TimeSinceEpoch::from(-0.0), TimeSinceEpoch::from(0.0));
        let mut nan: TimeSinceEpoch = TimeSinceEpoch::from(0.0);
        *nan = f64::NAN;
        assert_eq!(*(TimeSinceEpoch::from(1.0) - nan), 0.0);
        let mut tse: TimeSinceEpoch = TimeSinceEpoch::from(1.0);
        tse -= 10.0;
        assert_eq!(*tse, 0.0);
        tse += f64::NAN;
        assert_eq!(*tse, 0.0);
    }

    /// `+`, `-`, `+=` and `-=` all treat a negative right-hand side as 0.
    #[test]
    fn test_tse_negative_operand() {
        let base: TimeSinceEpoch = TimeSinceEpoch::from(100.0);
        assert_eq!(*(base + -10.0), 100.0);
        assert_eq!(*(base - -10.0), 100.0);
        let mut tse: TimeSinceEpoch = base;
        tse += -10.0;
        assert_eq!(*tse, 100.0);
        tse -= -10.0;
        assert_eq!(*tse, 100.0);
        tse -= 10i32;
        assert_eq!(*tse, 90.0);
    }

    #[cfg(feature = "serde")]
    #[test]
    fn test_tse_deserialize_clamps() {
        let tse: TimeSinceEpoch = serde_json::from_str("-5.5").unwrap();
        assert_eq!(*tse, 0.0);
        let tse: TimeSinceEpoch = serde_json::from_str("1.5").unwrap();
        assert_eq!(*tse, 1.5);
        assert_eq!(serde_json::to_string(&tse).unwrap(), "1.5");
    }

    #[test]
    fn test_systemtime_saturates() {
        let far: SystemTime = EPOCH + Duration::from_secs(1 << 38); // ~year 10680
        let st: SystemTime = SecondsSinceEpoch::from(u64::MAX).as_systemtime();
        assert!(st > far, "{st:?}");
        assert!(st.checked_add(Duration::from_secs(1)).is_none(), "Not saturated: {st:?}");
        let st: SystemTime = TimeSinceEpoch::from(f64::INFINITY).as_systemtime();
        assert!(st.checked_add(Duration::from_secs(1)).is_none(), "Not saturated: {st:?}");
        let mut neg: TimeSinceEpoch = TimeSinceEpoch::from(0.0);
        *neg = -5.0;
        assert_eq!(neg.as_systemtime(), EPOCH);
    }

    #[test]
    fn test_instant_future() {
        let ahead: Instant = Instant::now() + Duration::from_secs(3600);
        let sse: SecondsSinceEpoch = ahead.into();
        let lead: u64 = *sse - seconds_since_epoch();
        assert!((3599..=3601).contains(&lead), "Future Instant off: {lead} s ahead");
        let tse: TimeSinceEpoch = ahead.into();
        let lead: f64 = *tse - seconds_since_epoch_f64();
        assert!((lead - 3600.0).abs() < 0.5, "Future Instant off: {lead} s ahead");

        // and back: future timestamps map to future Instants
        let lead: Duration = tse.as_instant().saturating_duration_since(Instant::now());
        assert!(lead > Duration::from_secs(3599), "{lead:?}");
        let sse: SecondsSinceEpoch = SecondsSinceEpoch::from(seconds_since_epoch() + 3600);
        let lead: Duration = sse.as_instant().saturating_duration_since(Instant::now());
        assert!(lead > Duration::from_secs(3598), "{lead:?}");
    }

    #[test]
    fn test_instant_round_trip() {
        let then: Instant = Instant::now() - Duration::from_millis(1500);
        let back: Instant = TimeSinceEpoch::from(then).as_instant();
        let err: Duration = back.max(then) - back.min(then);
        assert!(err < Duration::from_millis(10), "Round trip off by {err:?}");
    }

    #[test]
    fn test_instant_saturates() {
        let far: Instant = SecondsSinceEpoch::from(u64::MAX).as_instant();
        assert!(far > Instant::now() + Duration::from_secs(1 << 38), "{far:?}");
        assert!(far.checked_add(Duration::from_secs(1)).is_none(), "Not saturated: {far:?}");
    }

    /// `into_secs_f64()` must agree with `into_duration()` wherever a `Duration` is exact.
    #[test]
    fn test_tse_numeric_operands() {
        let base: TimeSinceEpoch = TimeSinceEpoch::from(TEST_TIME);
        let t: f64 = TEST_TIME as f64;
        assert_eq!(*(base + 90u64), t + 90.0);
        assert_eq!(*(base + 90u32), t + 90.0);
        assert_eq!(*(base + 90i64), t + 90.0);
        assert_eq!(*(base + -90i32), t);
        assert_eq!(*(base + 0.5f32), t + 0.5);
        assert_eq!(*(base - 0.25f64), t - 0.25);
        assert_eq!(*(base - f64::NAN), t);
        // no nanosecond rounding on the way: a sub-ns step on a small value survives
        assert_eq!(*(TimeSinceEpoch::from(1.0) + 1e-10), 1.0 + 1e-10);
    }

    #[test]
    fn test_sse_add_saturates() {
        let max: SecondsSinceEpoch = SecondsSinceEpoch::from(u64::MAX);
        assert_eq!(*(max + Duration::from_secs(1)), u64::MAX);
        assert_eq!(*(max + Duration::MAX), u64::MAX);
        assert_eq!(*(max + 1u64), u64::MAX);
        assert_eq!(*(max + 1i32), u64::MAX);
        let mut sse: SecondsSinceEpoch = max;
        sse += 1u32;
        assert_eq!(*sse, u64::MAX);
    }

    #[test]
    fn test_add_non_finite_f64() {
        let sse: SecondsSinceEpoch = SecondsSinceEpoch::new_from(TEST_TIME);
        assert_eq!(*(sse + f64::NAN), TEST_TIME);
        assert_eq!(*(sse + f64::INFINITY), u64::MAX);
        assert_eq!(*(sse - f64::INFINITY), 0);
        assert_eq!(*(sse + 1.5f32), TEST_TIME + 1);
        let tse: TimeSinceEpoch = TimeSinceEpoch::from(TEST_TIME);
        assert_eq!(*(tse + f64::NAN), TEST_TIME as f64);
    }
}
