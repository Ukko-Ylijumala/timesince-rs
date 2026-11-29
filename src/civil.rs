// Copyright (c) 2026 Mikko Tanner. All rights reserved.
// License: MIT OR Apache-2.0

/*!
A moment as a calendar reads it, written and read back.

- [`UtcOffset`]: how far a clock is from UTC. A number the application
  gives, or (feature `local`) what the system's time zone says.
- [`CivilTime`]: year, month, day, hour, minute, second and nanosecond at
  such an offset, from seconds since the epoch (before it too) or from its
  parts, and back.
- [`DateFormat`]: one way of writing it, built in a `const`.

```
use timesince::{CivilTime, DateFormat, UtcOffset};

const LOG: DateFormat = DateFormat::TIME.fraction(3);

let t = CivilTime::at(1_262_272_831, UtcOffset::east(2, 0)).with_nanos(123_456_789);
assert_eq!(t.to_string(), "2009-12-31 17:20:31");
assert_eq!(LOG.format(t), "17:20:31.123");
assert_eq!(DateFormat::RFC3339.format(t), "2009-12-31T17:20:31+02:00");
assert_eq!(CivilTime::parse("2009-12-31T17:20:31+02:00").unwrap().unix_secs(), 1_262_272_831);
```
*/

use crate::{ParseError, SecondsSinceEpoch, TimeSinceEpoch};
use std::{
    fmt::{self, Display, Formatter, Write},
    str::FromStr,
    time::SystemTime,
};

#[cfg(all(feature = "local", unix))]
use std::{mem::MaybeUninit, sync::Once};

const SECS_PER_MIN: i64 = 60;
const SECS_PER_HOUR: i64 = 3600;
const SECS_PER_DAY: i64 = 86_400;
const NANOS_PER_SEC: u32 = 1_000_000_000;
const MONTHS: u8 = 12;

/* Calendar arithmetic in `civil_from_days()` and `days_from_civil()` */
/// Days from 0000-03-01, where the proleptic Gregorian eras start, to 1970-01-01.
const DAYS_TO_EPOCH: i64 = 719_468;
/// Days in a 400-year Gregorian era, and the years in one.
const DAYS_PER_ERA: i64 = 146_097;
const YEARS_PER_ERA: i64 = 400;

/// The furthest a clock is taken to be from UTC: a second short of a day, either way.
const MAX_OFFSET_SECS: i32 = 86_399;
/// The furthest year either way whose seconds since the epoch fit an `i64`, with room to spare.
const MAX_YEAR: i64 = 200_000_000_000;
/// The most digits of a second's fraction: nanoseconds.
const MAX_FRACTION: u8 = 9;
/// The fewest and the most digits a year is read with.
const YEAR_DIGITS: (usize, usize) = (4, 12);
/// A leap second is read as the second before it.
const LEAP_SECOND: u8 = 60;

/// Runs `tzset()` once, before the first conversion to local time.
#[cfg(all(feature = "local", unix))]
static TZ_INIT: Once = Once::new();

/* ######################################################################### */

/**
How far a clock is from UTC, in seconds east of it: `+02:00` is 7200.

An offset and not a time zone: it says nothing of daylight saving, so the
offset of one moment may not be that of another. With the `local` feature
[`UtcOffset::local_at`] asks the system for the offset at a given moment.
*/
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UtcOffset(i32);

impl UtcOffset {
    /// No offset.
    pub const UTC: UtcOffset = UtcOffset(0);

    /// So many seconds east of UTC (negative: west), kept within a day either way.
    pub const fn from_secs(secs: i32) -> Self {
        Self(if secs > MAX_OFFSET_SECS {
            MAX_OFFSET_SECS
        } else if secs < -MAX_OFFSET_SECS {
            -MAX_OFFSET_SECS
        } else {
            secs
        })
    }

    /// East of UTC by hours and minutes: `east(2, 0)` is `+02:00`.
    pub const fn east(hours: u8, minutes: u8) -> Self {
        Self::from_secs(hours as i32 * SECS_PER_HOUR as i32 + minutes as i32 * SECS_PER_MIN as i32)
    }

    /// West of UTC by hours and minutes: `west(3, 30)` is `-03:30`.
    pub const fn west(hours: u8, minutes: u8) -> Self {
        Self::from_secs(-(hours as i32 * SECS_PER_HOUR as i32 + minutes as i32 * SECS_PER_MIN as i32))
    }

    /// Seconds east of UTC.
    pub const fn secs(self) -> i32 {
        self.0
    }

    /// Whether this is UTC itself.
    pub const fn is_utc(self) -> bool {
        self.0 == 0
    }

    /**
    The offset of the system's time zone at a moment (seconds since the
    epoch), daylight saving included: `localtime_r()`, which reads `TZ` and
    `/etc/localtime`. UTC where the system cannot say.

    Changing `TZ` in the environment while another thread is in here is
    not safe, as with any use of the C library's time zone.
    */
    #[cfg(all(feature = "local", unix))]
    pub fn local_at(unix_secs: i64) -> Self {
        // `as` and back: where time_t is 32 bits wide, a moment that does not fit has no answer
        let t = unix_secs as libc::time_t;
        #[allow(clippy::useless_conversion)] // not useless where time_t is an i32
        if i64::from(t) != unix_secs {
            return Self::UTC;
        }
        // SAFETY: tzset() takes no arguments and only sets the C library's own state.
        TZ_INIT.call_once(|| unsafe { tzset() });
        let mut tm = MaybeUninit::<libc::tm>::zeroed();
        /*
        SAFETY: both pointers are to live values of the right types;
        localtime_r() fills `tm`, which all-zero bytes are a valid value
        of to begin with, and returns null where it could not.
        */
        let filled: bool = unsafe { !libc::localtime_r(&t, tm.as_mut_ptr()).is_null() };
        if !filled {
            return Self::UTC;
        }
        // SAFETY: initialised by zeroed(), and filled by localtime_r().
        let tm: libc::tm = unsafe { tm.assume_init() };
        i32::try_from(tm.tm_gmtoff).map_or(Self::UTC, Self::from_secs)
    }

    /// The offset of the system's time zone now. See [`local_at`](Self::local_at).
    #[cfg(all(feature = "local", unix))]
    pub fn local() -> Self {
        Self::local_at(unix_now().0)
    }
}

#[cfg(all(feature = "local", unix))]
extern "C" {
    /// POSIX `tzset()`: reads `TZ` into the C library's time zone state.
    fn tzset();
}

/// Formats as `Z` for UTC, `+02:00` or `-03:30` otherwise.
impl Display for UtcOffset {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write_offset(*self, OffsetStyle::Colon, f)
    }
}

/* ######################################################################### */

/**
A moment as a calendar and a clock read it at some [`UtcOffset`]: the
proleptic Gregorian calendar, years before 1970 and before year 1 too.

Made from seconds since the epoch ([`utc`](Self::utc), [`at`](Self::at),
with the `local` feature [`local`](Self::local)), from a
[`SecondsSinceEpoch`], a [`TimeSinceEpoch`] or a `SystemTime`, from its
parts ([`from_ymd_hms`](Self::from_ymd_hms)) or from a text
([`parse`](Self::parse)).

`Display` is `YYYY-MM-DD HH:MM:SS`; a [`DateFormat`] writes anything else.
Two values are equal when all their fields are, the offset among them:
compare [`unix_secs`](Self::unix_secs) to ask whether two are one moment.
*/
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct CivilTime {
    year: i64,
    month: u8,
    day: u8,
    hour: u8,
    minute: u8,
    second: u8,
    nanos: u32,
    offset: UtcOffset,
}

impl CivilTime {
    /// The moment so many seconds from the epoch (negative: before it), in UTC.
    pub const fn utc(unix_secs: i64) -> Self {
        Self::at(unix_secs, UtcOffset::UTC)
    }

    /// The moment so many seconds from the epoch, as a clock at `offset` reads it.
    pub const fn at(unix_secs: i64, offset: UtcOffset) -> Self {
        let local: i64 = unix_secs.saturating_add(offset.0 as i64);
        let (year, month, day) = civil_from_days(local.div_euclid(SECS_PER_DAY));
        let of_day: i64 = local.rem_euclid(SECS_PER_DAY);
        Self {
            year,
            month,
            day,
            hour: (of_day / SECS_PER_HOUR) as u8,
            minute: (of_day % SECS_PER_HOUR / SECS_PER_MIN) as u8,
            second: (of_day % SECS_PER_MIN) as u8,
            nanos: 0,
            offset,
        }
    }

    /// Now, in UTC.
    pub fn now() -> Self {
        SystemTime::now().into()
    }

    /// The moment so many seconds from the epoch, as the system's time zone has it then.
    /// See [`UtcOffset::local_at`].
    #[cfg(all(feature = "local", unix))]
    pub fn local(unix_secs: i64) -> Self {
        Self::at(unix_secs, UtcOffset::local_at(unix_secs))
    }

    /// Now, as the system's time zone has it. See [`UtcOffset::local_at`].
    #[cfg(all(feature = "local", unix))]
    pub fn now_local() -> Self {
        let (secs, nanos) = unix_now();
        Self::local(secs).with_nanos(nanos)
    }

    /**
    A date and a time of day from their parts, in UTC: `None` for a date
    no calendar has (a month 13, the 30th of February, a 29th in a year
    that does not leap), a time no clock shows, or a year too far for its
    seconds to be counted.

    ```
    use timesince::CivilTime;
    assert_eq!(CivilTime::from_ymd_hms(2009, 12, 31, 15, 20, 31).unwrap().unix_secs(), 1_262_272_831);
    assert!(CivilTime::from_ymd_hms(2023, 2, 29, 0, 0, 0).is_none());
    ```
    */
    pub const fn from_ymd_hms(year: i64, month: u8, day: u8, hour: u8, minute: u8, second: u8) -> Option<Self> {
        if year > MAX_YEAR || year < -MAX_YEAR || month == 0 || month > MONTHS {
            return None;
        }
        if day == 0 || day > days_in_month(year, month) || hour > 23 || minute > 59 || second > 59 {
            return None;
        }
        Some(Self { year, month, day, hour, minute, second, nanos: 0, offset: UtcOffset::UTC })
    }

    /// A date at midnight UTC. `None` as [`from_ymd_hms`](Self::from_ymd_hms) has it.
    pub const fn from_ymd(year: i64, month: u8, day: u8) -> Option<Self> {
        Self::from_ymd_hms(year, month, day, 0, 0, 0)
    }

    /// With this fraction of a second, in nanoseconds (a whole second or more: its last nanosecond).
    #[must_use]
    pub const fn with_nanos(mut self, nanos: u32) -> Self {
        self.nanos = if nanos < NANOS_PER_SEC { nanos } else { NANOS_PER_SEC - 1 };
        self
    }

    /// The same reading taken to be of a clock at `offset`: the fields stay, the moment moves.
    /// For parts that came without an offset, as from [`from_ymd_hms`](Self::from_ymd_hms).
    #[must_use]
    pub const fn assume_offset(mut self, offset: UtcOffset) -> Self {
        self.offset = offset;
        self
    }

    /// The same moment as a clock at `offset` reads it: the moment stays, the fields move.
    #[must_use]
    pub const fn to_offset(self, offset: UtcOffset) -> Self {
        Self::at(self.unix_secs(), offset).with_nanos(self.nanos)
    }

    /// The year; 0 is the year before year 1, and so on down.
    pub const fn year(&self) -> i64 {
        self.year
    }

    /// The month, 1 to 12.
    pub const fn month(&self) -> u8 {
        self.month
    }

    /// The day of the month, from 1.
    pub const fn day(&self) -> u8 {
        self.day
    }

    /// The hour, 0 to 23.
    pub const fn hour(&self) -> u8 {
        self.hour
    }

    /// The minute, 0 to 59.
    pub const fn minute(&self) -> u8 {
        self.minute
    }

    /// The second, 0 to 59.
    pub const fn second(&self) -> u8 {
        self.second
    }

    /// The fraction of the second, in nanoseconds.
    pub const fn nanos(&self) -> u32 {
        self.nanos
    }

    /// The offset of the clock the fields were read from.
    pub const fn offset(&self) -> UtcOffset {
        self.offset
    }

    /// Days from 1970-01-01 to this date, as the fields have it (the offset left out).
    pub const fn unix_days(&self) -> i64 {
        days_from_civil(self.year, self.month, self.day)
    }

    /// Seconds from the epoch to this moment, the offset taken into account; the fraction left out.
    pub const fn unix_secs(&self) -> i64 {
        let of_day: i64 =
            self.hour as i64 * SECS_PER_HOUR + self.minute as i64 * SECS_PER_MIN + self.second as i64;
        // wrapping: at the very ends of i64 a step on the way may leave it, the sum does not
        self.unix_days()
            .wrapping_mul(SECS_PER_DAY)
            .wrapping_add(of_day)
            .wrapping_sub(self.offset.0 as i64)
    }

    /**
    A date, or a date and a time, read from a text: ISO 8601 as RFC 3339
    writes it, and a little more loosely.

    - `2009-12-31`: the date, at midnight
    - `2009-12-31 15:20`, `2009-12-31T15:20:31`, `2009-12-31t15:20:31.123456`:
      a space or a `T` between, seconds and their fraction as given (a
      fraction past nanoseconds is cut; `:60` is read as `:59`)
    - an offset at the end: `Z`, `+02:00`, `-0330`, `+02`. Without one the
      time is taken as UTC; [`assume_offset`](Self::assume_offset) says
      otherwise
    - a year of four digits or more, with a `-` for one before year 0

    # Errors
    [`ParseError::Empty`] for nothing, [`ParseError::Syntax`] for a text
    not written so, [`ParseError::OutOfRange`] for a date or a time that
    does not exist.

    ```
    use timesince::{CivilTime, ParseError};
    let t = CivilTime::parse("2009-12-31 15:20:31").unwrap();
    assert_eq!((t.year(), t.month(), t.day(), t.hour()), (2009, 12, 31, 15));
    assert_eq!(CivilTime::parse("2009-12-31").unwrap().unix_days(), 14_609);
    assert_eq!(CivilTime::parse("2009-02-30"), Err(ParseError::OutOfRange));
    ```
    */
    pub fn parse(text: &str) -> Result<Self, ParseError> {
        let mut rest = Reader(text.trim().as_bytes());
        if rest.0.is_empty() {
            return Err(ParseError::Empty);
        }

        let negative: bool = rest.eat(b'-');
        let year: u64 = rest.number(YEAR_DIGITS.0, YEAR_DIGITS.1).ok_or(ParseError::Syntax)?;
        let month: u64 = rest.after(b'-').ok_or(ParseError::Syntax)?;
        let day: u64 = rest.after(b'-').ok_or(ParseError::Syntax)?;

        let (mut hour, mut minute, mut second, mut nanos): (u64, u64, u64, u32) = (0, 0, 0, 0);
        let mut offset = UtcOffset::UTC;
        if !rest.0.is_empty() {
            if !(rest.eat(b'T') || rest.eat(b't') || rest.eat(b' ')) {
                return Err(ParseError::Syntax);
            }
            hour = rest.number(2, 2).ok_or(ParseError::Syntax)?;
            minute = rest.after(b':').ok_or(ParseError::Syntax)?;
            if rest.eat(b':') {
                second = rest.number(2, 2).ok_or(ParseError::Syntax)?;
                if rest.eat(b'.') || rest.eat(b',') {
                    nanos = rest.fraction().ok_or(ParseError::Syntax)?;
                }
            }
            offset = rest.offset()?;
            if !rest.0.is_empty() {
                return Err(ParseError::Syntax);
            }
        }

        let year: i64 = i64::try_from(year).map_err(|_| ParseError::OutOfRange)?;
        let second: u64 = if second == u64::from(LEAP_SECOND) { second - 1 } else { second };
        let part = |v: u64| u8::try_from(v).map_err(|_| ParseError::OutOfRange);
        Self::from_ymd_hms(
            if negative { -year } else { year },
            part(month)?,
            part(day)?,
            part(hour)?,
            part(minute)?,
            part(second)?,
        )
        .map(|t| t.with_nanos(nanos).assume_offset(offset))
        .ok_or(ParseError::OutOfRange)
    }
}

/// Formats as `YYYY-MM-DD HH:MM:SS`, as the fields have it: [`DateFormat::DATE_TIME`].
impl Display for CivilTime {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        DateFormat::DATE_TIME.write(self, f)
    }
}

impl FromStr for CivilTime {
    type Err = ParseError;

    /// See [`CivilTime::parse`].
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s)
    }
}

impl From<SecondsSinceEpoch> for CivilTime {
    /// In UTC. A count past `i64::MAX` seconds is that many.
    fn from(t: SecondsSinceEpoch) -> Self {
        Self::utc(i64::try_from(t.get()).unwrap_or(i64::MAX))
    }
}

impl From<TimeSinceEpoch> for CivilTime {
    /// In UTC, to the microsecond: what an `f64` of present-day seconds can tell apart.
    fn from(t: TimeSinceEpoch) -> Self {
        // rounded as `TimeSinceEpoch`'s `Display` rounds, so the two agree
        let whole: f64 = t.get().trunc();
        let micros: u32 = ((t.get() - whole) * 1e6).round() as u32; // 0..=1_000_000
        let secs: i64 = (whole as i64).saturating_add(i64::from(micros / 1_000_000));
        Self::utc(secs).with_nanos(micros % 1_000_000 * 1_000)
    }
}

impl From<SystemTime> for CivilTime {
    /// In UTC, a time before the epoch too.
    fn from(t: SystemTime) -> Self {
        let (secs, nanos) = unix_parts(t);
        Self::utc(secs).with_nanos(nanos)
    }
}

impl From<CivilTime> for SecondsSinceEpoch {
    /// The moment; one before the epoch is the epoch.
    fn from(t: CivilTime) -> Self {
        SecondsSinceEpoch::from(t.unix_secs())
    }
}

impl From<CivilTime> for TimeSinceEpoch {
    /// The moment with its fraction; one before the epoch is the epoch.
    fn from(t: CivilTime) -> Self {
        TimeSinceEpoch::new_from(t.unix_secs() as f64 + f64::from(t.nanos) / f64::from(NANOS_PER_SEC))
    }
}

/* ######################################################################### */

/// How much of the time of day a [`DateFormat`] writes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TimePart {
    /// None of it: a date alone.
    None,
    /// Hours and minutes: `15:20`.
    Minutes,
    /// Hours, minutes and seconds, and the fraction if the layout has one: `15:20:31`.
    Seconds,
}

/// How a [`DateFormat`] writes the offset from UTC.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OffsetStyle {
    /// Not at all.
    None,
    /// As RFC 3339 does: `Z` for UTC, `+02:00` otherwise.
    Colon,
    /// As ISO 8601's basic form and e-mail do: `+0200`, and `+0000` for UTC.
    Basic,
}

/**
One way of writing a date and a time, and what [`CivilTime`]'s `Display`
is one of. Built in a `const`: start from a preset, change what differs.

| Preset      | Writes                       |
|-------------|------------------------------|
| `DATE_TIME` | `2009-12-31 15:20:31`        |
| `DATE`      | `2009-12-31`                 |
| `TIME`      | `15:20:31`                   |
| `RFC3339`   | `2009-12-31T15:20:31Z`, `2009-12-31T17:20:31+02:00` |
| `COMPACT`   | `2009-12-31-152031`, for a file's name |

What is written is the reading of the clock the [`CivilTime`] was made at;
a layout moves no time to another offset. [`format`](Self::format) takes
anything that becomes a `CivilTime`: one, a [`SecondsSinceEpoch`], a
[`TimeSinceEpoch`] or a `SystemTime` (the last three in UTC).

```
use timesince::{CivilTime, DateFormat, OffsetStyle, SecondsSinceEpoch, TimePart};

const MINUTES: DateFormat = DateFormat::DATE_TIME.time(TimePart::Minutes);
const MILLIS: DateFormat = DateFormat::RFC3339.fraction(3).offset(OffsetStyle::Basic);

let t = SecondsSinceEpoch::new_from(1_262_272_831u64);
assert_eq!(DateFormat::DATE.format(t), "2009-12-31");
assert_eq!(MINUTES.format(t), "2009-12-31 15:20");
assert_eq!(MILLIS.format(t), "2009-12-31T15:20:31.000+0000");
assert_eq!(DateFormat::COMPACT.format(CivilTime::utc(0)), "1970-01-01-000000");
```
*/
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DateFormat {
    date: bool,
    time: TimePart,
    date_sep: &'static str,
    join: &'static str,
    time_sep: &'static str,
    fraction: u8,
    offset: OffsetStyle,
}

impl DateFormat {
    /// `2009-12-31 15:20:31`
    pub const DATE_TIME: DateFormat = DateFormat {
        date: true,
        time: TimePart::Seconds,
        date_sep: "-",
        join: " ",
        time_sep: ":",
        fraction: 0,
        offset: OffsetStyle::None,
    };

    /// `2009-12-31`
    pub const DATE: DateFormat = DateFormat::DATE_TIME.time(TimePart::None);

    /// `15:20:31`
    pub const TIME: DateFormat = DateFormat::DATE_TIME.date(false);

    /// `2009-12-31T15:20:31Z`, `2009-12-31T17:20:31+02:00`
    pub const RFC3339: DateFormat = DateFormat::DATE_TIME.join("T").offset(OffsetStyle::Colon);

    /// `2009-12-31-152031`: nothing a file's name cannot have, and sorting by name sorts by time.
    pub const COMPACT: DateFormat = DateFormat::DATE_TIME.join("-").time_sep("");

    /// Whether the date is written.
    #[must_use]
    pub const fn date(mut self, date: bool) -> Self {
        self.date = date;
        self
    }

    /// How much of the time of day is written.
    #[must_use]
    pub const fn time(mut self, time: TimePart) -> Self {
        self.time = time;
        self
    }

    /// What stands between year, month and day: `-`, `/`, `.` or nothing.
    #[must_use]
    pub const fn date_sep(mut self, sep: &'static str) -> Self {
        self.date_sep = sep;
        self
    }

    /// What stands between the date and the time: a space, a `T`.
    #[must_use]
    pub const fn join(mut self, join: &'static str) -> Self {
        self.join = join;
        self
    }

    /// What stands between hours, minutes and seconds: `:` or nothing.
    #[must_use]
    pub const fn time_sep(mut self, sep: &'static str) -> Self {
        self.time_sep = sep;
        self
    }

    /// The digits of the second's fraction, 0 to 9: 3 is milliseconds. Cut, not rounded, as a clock is read.
    #[must_use]
    pub const fn fraction(mut self, digits: u8) -> Self {
        self.fraction = if digits > MAX_FRACTION { MAX_FRACTION } else { digits };
        self
    }

    /// How the offset from UTC is written.
    #[must_use]
    pub const fn offset(mut self, offset: OffsetStyle) -> Self {
        self.offset = offset;
        self
    }

    /// `t` as text.
    pub fn format(&self, t: impl Into<CivilTime>) -> String {
        let mut out = String::new();
        // writing into a String cannot fail
        let _ = self.write(&t.into(), &mut out);
        out
    }

    /// `t` as something to print, for `format!` and `write!` without a `String`
    /// in between. A width and an alignment are honoured.
    pub fn display(&self, t: impl Into<CivilTime>) -> Dated {
        Dated { how: *self, when: t.into() }
    }

    fn write(&self, t: &CivilTime, out: &mut impl Write) -> fmt::Result {
        if self.date {
            if t.year < 0 {
                out.write_char('-')?;
            }
            let sep: &str = self.date_sep;
            write!(out, "{:04}{sep}{:02}{sep}{:02}", t.year.unsigned_abs(), t.month, t.day)?;
        }
        if self.time != TimePart::None {
            if self.date {
                out.write_str(self.join)?;
            }
            write!(out, "{:02}{}{:02}", t.hour, self.time_sep, t.minute)?;
        }
        if self.time == TimePart::Seconds {
            write!(out, "{}{:02}", self.time_sep, t.second)?;
            if self.fraction > 0 {
                let digits: u32 = u32::from(self.fraction.min(MAX_FRACTION));
                let cut: u32 = t.nanos / 10u32.pow(u32::from(MAX_FRACTION) - digits);
                write!(out, ".{cut:0width$}", width = digits as usize)?;
            }
        }
        write_offset(t.offset, self.offset, out)
    }
}

/// A moment in a [`DateFormat`], printed by `Display`. From [`DateFormat::display`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Dated {
    how: DateFormat,
    when: CivilTime,
}

impl Display for Dated {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        if f.width().is_none() {
            return self.how.write(&self.when, f);
        }
        f.pad(&self.how.format(self.when))
    }
}

/* ######################################################################### */

/// An offset as `style` writes it, to the minute.
fn write_offset(offset: UtcOffset, style: OffsetStyle, out: &mut impl Write) -> fmt::Result {
    let colon: &str = match style {
        OffsetStyle::None => return Ok(()),
        OffsetStyle::Colon if offset.is_utc() => return out.write_char('Z'),
        OffsetStyle::Colon => ":",
        OffsetStyle::Basic => "",
    };
    let sign: char = if offset.0 < 0 { '-' } else { '+' };
    let minutes: u32 = offset.0.unsigned_abs() / SECS_PER_MIN as u32;
    write!(out, "{sign}{:02}{colon}{:02}", minutes / 60, minutes % 60)
}

/**
(year, month, day) of a day count from 1970-01-01, days before it too.
Howard Hinnant's `civil_from_days()` (<https://howardhinnant.github.io/date_algorithms.html>):
400-year eras of years that start on March 1st, which puts the leap day at
the end of the year.
*/
pub(crate) const fn civil_from_days(days: i64) -> (i64, u8, u8) {
    let z: i64 = days + DAYS_TO_EPOCH;
    /*
    The era, and the day of it, [0, 146096]. From 0000-03-01 on, which is
    every date the unsigned timestamps hold, `z` is not negative and the
    plain unsigned division does; only earlier days need the floor.
    */
    let (era, doe): (i64, u32) = if z >= 0 {
        ((z as u64 / DAYS_PER_ERA as u64) as i64, (z as u64 % DAYS_PER_ERA as u64) as u32)
    } else {
        (z.div_euclid(DAYS_PER_ERA), z.rem_euclid(DAYS_PER_ERA) as u32)
    };
    // the rest is counted within one era: small numbers, none negative
    let yoe: u32 = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365; // year of era, [0, 399]
    let doy: u32 = doe - (365 * yoe + yoe / 4 - yoe / 100); // day of March-based year, [0, 365]
    let mp: u32 = (5 * doy + 2) / 153; // March-based month, [0, 11]
    let day: u8 = (doy - (153 * mp + 2) / 5 + 1) as u8;
    let month: u8 = (if mp < 10 { mp + 3 } else { mp - 9 }) as u8;
    let year: i64 = era * YEARS_PER_ERA + yoe as i64 + (month <= 2) as i64;
    (year, month, day)
}

/// Days from 1970-01-01 to a date: Hinnant's `days_from_civil()`, the other way round.
const fn days_from_civil(year: i64, month: u8, day: u8) -> i64 {
    let y: i64 = if month <= 2 { year - 1 } else { year };
    let era: i64 = y.div_euclid(YEARS_PER_ERA);
    let yoe: i64 = y.rem_euclid(YEARS_PER_ERA); // year of era, [0, 399]
    let mp: i64 = (month as i64 + 9) % 12; // March-based month, [0, 11]
    let doy: i64 = (153 * mp + 2) / 5 + day as i64 - 1; // day of March-based year, [0, 365]
    let doe: i64 = yoe * 365 + yoe / 4 - yoe / 100 + doy; // day of era, [0, 146096]
    era * DAYS_PER_ERA + doe - DAYS_TO_EPOCH
}

/// Whether a year has a 29th of February.
const fn is_leap_year(year: i64) -> bool {
    year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
}

/// The days of a month, 1 to 12, in a year; 31 for a month that is none.
pub(crate) const fn days_in_month(year: i64, month: u8) -> u8 {
    match month {
        2 if is_leap_year(year) => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

/// A `SystemTime` as seconds from the epoch, negative before it, and the nanoseconds past that second.
fn unix_parts(t: SystemTime) -> (i64, u32) {
    match t.duration_since(SystemTime::UNIX_EPOCH) {
        Ok(d) => (i64::try_from(d.as_secs()).unwrap_or(i64::MAX), d.subsec_nanos()),
        Err(before) => {
            let d = before.duration();
            let secs: i64 = i64::try_from(d.as_secs()).map_or(i64::MIN, |s| -s);
            match d.subsec_nanos() {
                0 => (secs, 0),
                // a part of a second before a whole one: that second, and what is left of it
                nanos => (secs.saturating_sub(1), NANOS_PER_SEC - nanos),
            }
        }
    }
}

/// Now, as [`unix_parts`] has it.
#[cfg(all(feature = "local", unix))]
fn unix_now() -> (i64, u32) {
    unix_parts(SystemTime::now())
}

/* ===== reading ===== */

/// What is left of a text being read, a byte at a time.
struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    /// Past `byte`, if it is next.
    fn eat(&mut self, byte: u8) -> bool {
        let found: bool = self.0.first() == Some(&byte);
        if found {
            self.0 = &self.0[1..];
        }
        found
    }

    /// A number of `min` to `max` digits, and not a digit after it.
    fn number(&mut self, min: usize, max: usize) -> Option<u64> {
        let len: usize = self.0.iter().take_while(|b| b.is_ascii_digit()).count();
        if len < min || len > max {
            return None;
        }
        let (digits, rest) = self.0.split_at(len);
        self.0 = rest;
        Some(digits.iter().fold(0, |n, b| n * 10 + u64::from(b - b'0')))
    }

    /// Two digits, whatever follows them: the hours of `+0200`.
    fn pair(&mut self) -> Option<u64> {
        let (pair, rest) = self.0.split_at_checked(2)?;
        if !pair.iter().all(u8::is_ascii_digit) {
            return None;
        }
        self.0 = rest;
        Some(u64::from(pair[0] - b'0') * 10 + u64::from(pair[1] - b'0'))
    }

    /// A two-digit number after `sep`.
    fn after(&mut self, sep: u8) -> Option<u64> {
        if !self.eat(sep) {
            return None;
        }
        self.number(2, 2)
    }

    /// A second's fraction as nanoseconds: one digit at least, those past the ninth cut.
    fn fraction(&mut self) -> Option<u32> {
        let len: usize = self.0.iter().take_while(|b| b.is_ascii_digit()).count();
        if len == 0 {
            return None;
        }
        let (digits, rest) = self.0.split_at(len);
        self.0 = rest;
        let kept: usize = len.min(MAX_FRACTION as usize);
        let value: u32 = digits[..kept].iter().fold(0, |n, b| n * 10 + u32::from(b - b'0'));
        Some(value * 10u32.pow(MAX_FRACTION as u32 - kept as u32))
    }

    /// An offset, if one is next: `Z`, `+02:00`, `-0330`, `+02`. UTC if none is.
    fn offset(&mut self) -> Result<UtcOffset, ParseError> {
        if self.eat(b'Z') || self.eat(b'z') {
            return Ok(UtcOffset::UTC);
        }
        let west: bool = match self.0.first() {
            Some(b'+') => false,
            Some(b'-') => true,
            _ => return Ok(UtcOffset::UTC),
        };
        self.0 = &self.0[1..];
        let hours: u64 = self.pair().ok_or(ParseError::Syntax)?;
        self.eat(b':');
        let minutes: u64 = match self.0.is_empty() {
            true => 0,
            false => self.pair().ok_or(ParseError::Syntax)?,
        };
        if hours > 23 || minutes > 59 {
            return Err(ParseError::OutOfRange);
        }
        let (hours, minutes) = (hours as u8, minutes as u8);
        Ok(if west { UtcOffset::west(hours, minutes) } else { UtcOffset::east(hours, minutes) })
    }
}

/* ######################################################################### */

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    /// 2009-12-31 15:20:31 UTC
    const TEST_TIME: i64 = 1_262_272_831;
    const EPOCH: SystemTime = SystemTime::UNIX_EPOCH;

    fn fields(t: CivilTime) -> (i64, u8, u8, u8, u8, u8) {
        (t.year(), t.month(), t.day(), t.hour(), t.minute(), t.second())
    }

    #[test]
    fn utc_fields() {
        assert_eq!(fields(CivilTime::utc(0)), (1970, 1, 1, 0, 0, 0));
        assert_eq!(fields(CivilTime::utc(TEST_TIME)), (2009, 12, 31, 15, 20, 31));
        assert_eq!(fields(CivilTime::utc(951_782_400)), (2000, 2, 29, 0, 0, 0));
        // before the epoch
        assert_eq!(fields(CivilTime::utc(-1)), (1969, 12, 31, 23, 59, 59));
        assert_eq!(fields(CivilTime::utc(-86_400)), (1969, 12, 31, 0, 0, 0));
        assert_eq!(fields(CivilTime::utc(-2_208_988_800)), (1900, 1, 1, 0, 0, 0));
        assert_eq!(fields(CivilTime::utc(-62_167_219_200)), (0, 1, 1, 0, 0, 0));
        assert_eq!(fields(CivilTime::utc(-62_167_219_201)), (-1, 12, 31, 23, 59, 59));
    }

    #[test]
    fn agrees_with_the_unsigned_calendar() {
        // every 100,003 s over ~3200 years: all seconds of a day, all days of an era
        let mut secs: u64 = 0;
        while secs < 100_000_000_000 {
            let (y, m, d, h, min, s) = crate::year_month_day_h_m_s(secs);
            let t = CivilTime::utc(secs as i64);
            assert_eq!(fields(t), (i64::from(y), m as u8, d as u8, h as u8, min as u8, s as u8), "at {secs}");
            assert_eq!(t.unix_secs(), secs as i64, "back from {secs}");
            secs += 100_003;
        }
    }

    #[test]
    fn there_and_back_before_the_epoch() {
        let mut secs: i64 = -70_000_000_000;
        while secs < 0 {
            let t = CivilTime::utc(secs);
            assert_eq!(t.unix_secs(), secs);
            assert!(t.day() >= 1 && t.day() <= days_in_month(t.year(), t.month()), "at {secs}");
            assert_eq!(t.unix_days(), secs.div_euclid(SECS_PER_DAY));
            secs += 999_983;
        }
    }

    #[test]
    fn the_ends_of_i64() {
        for secs in [i64::MIN, i64::MIN + 1, i64::MAX - 1, i64::MAX] {
            assert_eq!(CivilTime::utc(secs).unix_secs(), secs);
        }
        // an offset past the end stops at it: no panic, no wrap to the other end
        assert!(CivilTime::at(i64::MAX, UtcOffset::east(14, 0)).year() > 0);
        assert!(CivilTime::at(i64::MIN, UtcOffset::west(12, 0)).year() < 0);
    }

    #[test]
    fn offsets() {
        let helsinki = CivilTime::at(TEST_TIME, UtcOffset::east(2, 0));
        assert_eq!(fields(helsinki), (2009, 12, 31, 17, 20, 31));
        assert_eq!(helsinki.unix_secs(), TEST_TIME);
        // over midnight, and over the year
        let tokyo = helsinki.to_offset(UtcOffset::east(9, 0));
        assert_eq!(fields(tokyo), (2010, 1, 1, 0, 20, 31));
        assert_eq!(tokyo.unix_secs(), TEST_TIME);
        let newfoundland = CivilTime::at(TEST_TIME, UtcOffset::west(3, 30));
        assert_eq!(fields(newfoundland), (2009, 12, 31, 11, 50, 31));

        // the same fields at another offset are another moment
        let assumed = CivilTime::utc(TEST_TIME).assume_offset(UtcOffset::east(2, 0));
        assert_eq!(fields(assumed), (2009, 12, 31, 15, 20, 31));
        assert_eq!(assumed.unix_secs(), TEST_TIME - 7200);

        assert_eq!(UtcOffset::from_secs(1_000_000).secs(), MAX_OFFSET_SECS);
        assert_eq!(UtcOffset::from_secs(-1_000_000).secs(), -MAX_OFFSET_SECS);
        assert_eq!(UtcOffset::UTC.to_string(), "Z");
        assert_eq!(UtcOffset::east(5, 45).to_string(), "+05:45");
        assert_eq!(UtcOffset::west(3, 30).to_string(), "-03:30");
        assert!(UtcOffset::default().is_utc());
    }

    #[test]
    fn from_parts() {
        let t = CivilTime::from_ymd_hms(2009, 12, 31, 15, 20, 31).unwrap();
        assert_eq!(t, CivilTime::utc(TEST_TIME));
        assert_eq!(CivilTime::from_ymd(1970, 1, 1).unwrap().unix_secs(), 0);
        assert_eq!(CivilTime::from_ymd(2009, 12, 31).unwrap().unix_days(), 14_609);
        assert_eq!(CivilTime::from_ymd(1969, 12, 31).unwrap().unix_days(), -1);
        assert!(CivilTime::from_ymd(2024, 2, 29).is_some());
        assert!(CivilTime::from_ymd(2000, 2, 29).is_some());
        for (y, m, d, h, min, s) in [
            (2023, 2, 29, 0, 0, 0),
            (1900, 2, 29, 0, 0, 0),
            (2023, 0, 1, 0, 0, 0),
            (2023, 13, 1, 0, 0, 0),
            (2023, 4, 31, 0, 0, 0),
            (2023, 1, 0, 0, 0, 0),
            (2023, 1, 1, 24, 0, 0),
            (2023, 1, 1, 0, 60, 0),
            (2023, 1, 1, 0, 0, 60),
            (MAX_YEAR + 1, 1, 1, 0, 0, 0),
            (-MAX_YEAR - 1, 1, 1, 0, 0, 0),
        ] {
            assert!(CivilTime::from_ymd_hms(y, m, d, h, min, s).is_none(), "{y}-{m}-{d} {h}:{min}:{s}");
        }
        // the furthest years count without leaving i64
        let far = CivilTime::from_ymd(MAX_YEAR, 12, 31).unwrap();
        assert_eq!(CivilTime::utc(far.unix_secs()), far);
        let far = CivilTime::from_ymd(-MAX_YEAR, 1, 1).unwrap();
        assert_eq!(CivilTime::utc(far.unix_secs()), far);
    }

    #[test]
    fn from_the_crates_own_types_and_systemtime() {
        let sse = SecondsSinceEpoch::from(TEST_TIME);
        assert_eq!(CivilTime::from(sse).to_string(), sse.to_string());
        assert_eq!(SecondsSinceEpoch::from(CivilTime::utc(TEST_TIME)), sse);
        assert_eq!(*SecondsSinceEpoch::from(CivilTime::utc(-5)), 0);
        assert_eq!(CivilTime::from(SecondsSinceEpoch::new_from(u64::MAX)), CivilTime::utc(i64::MAX));

        let tse = TimeSinceEpoch::new_from(TEST_TIME as f64 + 0.123);
        let t = CivilTime::from(tse);
        assert_eq!(t.nanos(), 123_000_000);
        assert_eq!(DateFormat::DATE_TIME.fraction(3).format(tse), tse.to_string());
        assert!((*TimeSinceEpoch::from(t) - *tse).abs() < 1e-6);
        // a hair below the next second carries into it, as its Display does
        let carried = CivilTime::from(TimeSinceEpoch::new_from(TEST_TIME as f64 + 0.999_999_9));
        assert_eq!((carried.second(), carried.nanos()), (32, 0));

        let after = CivilTime::from(EPOCH + Duration::new(TEST_TIME as u64, 500));
        assert_eq!((after.unix_secs(), after.nanos()), (TEST_TIME, 500));
        if let Some(before) = EPOCH.checked_sub(Duration::new(1, 250_000_000)) {
            // 1.25 s before the epoch: the second -2, and three quarters of it
            let t = CivilTime::from(before);
            assert_eq!((t.unix_secs(), t.nanos()), (-2, 750_000_000));
            assert_eq!(fields(t), (1969, 12, 31, 23, 59, 58));
        }
        if let Some(before) = EPOCH.checked_sub(Duration::from_secs(60)) {
            assert_eq!((CivilTime::from(before).unix_secs(), CivilTime::from(before).nanos()), (-60, 0));
        }

        let (before, now, after) = (SystemTime::now(), CivilTime::now(), SystemTime::now());
        assert!(now.unix_secs() >= CivilTime::from(before).unix_secs());
        assert!(now.unix_secs() <= CivilTime::from(after).unix_secs());
        assert!(now.offset().is_utc());
    }

    #[test]
    fn layouts() {
        let t = CivilTime::at(TEST_TIME, UtcOffset::east(2, 0)).with_nanos(123_456_789);
        assert_eq!(t.to_string(), "2009-12-31 17:20:31");
        for (layout, expected) in [
            (DateFormat::DATE_TIME, "2009-12-31 17:20:31"),
            (DateFormat::DATE, "2009-12-31"),
            (DateFormat::TIME, "17:20:31"),
            (DateFormat::RFC3339, "2009-12-31T17:20:31+02:00"),
            (DateFormat::COMPACT, "2009-12-31-172031"),
            (DateFormat::TIME.fraction(3), "17:20:31.123"),
            (DateFormat::TIME.fraction(6), "17:20:31.123456"),
            (DateFormat::TIME.fraction(200), "17:20:31.123456789"),
            (DateFormat::TIME.time(TimePart::Minutes), "17:20"),
            // no seconds, so no fraction of one
            (DateFormat::TIME.time(TimePart::Minutes).fraction(3), "17:20"),
            (DateFormat::DATE.date_sep("/"), "2009/12/31"),
            (DateFormat::DATE.date_sep(""), "20091231"),
            (DateFormat::RFC3339.offset(OffsetStyle::Basic), "2009-12-31T17:20:31+0200"),
            (DateFormat::RFC3339.fraction(3), "2009-12-31T17:20:31.123+02:00"),
            (DateFormat::DATE.offset(OffsetStyle::Colon), "2009-12-31+02:00"),
            (DateFormat::DATE_TIME.date(false).time(TimePart::None), ""),
        ] {
            assert_eq!(layout.format(t), expected);
        }
        assert_eq!(DateFormat::RFC3339.format(CivilTime::utc(TEST_TIME)), "2009-12-31T15:20:31Z");
        let basic = DateFormat::RFC3339.offset(OffsetStyle::Basic);
        assert_eq!(basic.format(CivilTime::utc(0)), "1970-01-01T00:00:00+0000");
        let west = CivilTime::at(TEST_TIME, UtcOffset::west(3, 30));
        assert_eq!(DateFormat::RFC3339.format(west), "2009-12-31T11:50:31-03:30");
        // the fraction is cut, as a clock is read
        assert_eq!(DateFormat::TIME.fraction(1).format(CivilTime::utc(0).with_nanos(999_999_999)), "00:00:00.9");
        assert_eq!(CivilTime::utc(0).with_nanos(u32::MAX).nanos(), NANOS_PER_SEC - 1);
    }

    #[test]
    fn years_of_few_and_many_digits() {
        assert_eq!(CivilTime::from_ymd(44, 3, 15).unwrap().to_string(), "0044-03-15 00:00:00");
        assert_eq!(CivilTime::from_ymd(-44, 3, 15).unwrap().to_string(), "-0044-03-15 00:00:00");
        assert_eq!(DateFormat::DATE.format(CivilTime::from_ymd(12_345, 1, 2).unwrap()), "12345-01-02");
        assert_eq!(CivilTime::parse("-0044-03-15").unwrap(), CivilTime::from_ymd(-44, 3, 15).unwrap());
        assert_eq!(CivilTime::parse("12345-01-02").unwrap().year(), 12_345);
    }

    #[test]
    fn display_pads() {
        let t = CivilTime::utc(TEST_TIME);
        assert_eq!(format!("{}", DateFormat::TIME.display(t)), "15:20:31");
        assert_eq!(format!("{:>10}|", DateFormat::TIME.display(t)), "  15:20:31|");
        assert_eq!(format!("{:<12}|", DateFormat::DATE.display(t)), "2009-12-31  |");
        assert_eq!(DateFormat::DATE_TIME.display(SecondsSinceEpoch::from(TEST_TIME)).to_string(), t.to_string());
    }

    #[test]
    fn parse_ok() {
        let utc = CivilTime::utc(TEST_TIME);
        for (text, expected) in [
            ("2009-12-31 15:20:31", utc),
            ("2009-12-31T15:20:31", utc),
            ("2009-12-31t15:20:31Z", utc),
            ("  2009-12-31T15:20:31z  ", utc),
            ("2009-12-31T15:20:31+00:00", utc),
            ("2009-12-31T15:20:31.5", utc.with_nanos(500_000_000)),
            ("2009-12-31T15:20:31,123456789", utc.with_nanos(123_456_789)),
            ("2009-12-31T15:20:31.1234567899999Z", utc.with_nanos(123_456_789)),
            ("2009-12-31 15:20", CivilTime::utc(TEST_TIME - 31)),
            ("2009-12-31", CivilTime::utc(TEST_TIME - 15 * 3600 - 20 * 60 - 31)),
            ("2016-12-31T23:59:60Z", CivilTime::from_ymd_hms(2016, 12, 31, 23, 59, 59).unwrap()),
        ] {
            assert_eq!(CivilTime::parse(text), Ok(expected), "Failed: '{text}'");
        }
        for (text, offset) in [
            ("2009-12-31T17:20:31+02:00", UtcOffset::east(2, 0)),
            ("2009-12-31T17:20:31+0200", UtcOffset::east(2, 0)),
            ("2009-12-31T17:20:31+02", UtcOffset::east(2, 0)),
            ("2009-12-31 11:50:31-03:30", UtcOffset::west(3, 30)),
            ("2009-12-31 11:50-0330", UtcOffset::west(3, 30)),
        ] {
            let t = CivilTime::parse(text).unwrap_or_else(|e| panic!("'{text}': {e}"));
            assert_eq!(t.offset(), offset, "Failed: '{text}'");
            assert_eq!(t.unix_secs() / 60, TEST_TIME / 60, "Failed: '{text}'");
        }
        assert_eq!("2009-12-31".parse::<CivilTime>().unwrap().unix_days(), 14_609);
    }

    #[test]
    fn parse_err() {
        assert_eq!(CivilTime::parse(""), Err(ParseError::Empty));
        assert_eq!(CivilTime::parse("   "), Err(ParseError::Empty));
        for text in [
            "2009", "2009-12", "2009-1-31", "09-12-31", "2009/12/31", "2009-12-31x",
            "2009-12-31T", "2009-12-31 15", "2009-12-31 15:2", "2009-12-31 15:20:", "2009-12-31 15:20:31.",
            "2009-12-31 15:20:31 Z", "2009-12-31 15:20:31+2", "2009-12-31 15:20:31+02:0", "2009-12-31 15:20:31Zx",
            "2009-12-31 15:20:31+02:00x", "+2009-12-31", "2009-12-31-15:20", "today", "1234567890123-01-01",
            "2009-12-311", "2009-12-31 152031", "２００９-12-31",
        ] {
            assert_eq!(CivilTime::parse(text), Err(ParseError::Syntax), "Failed: '{text}'");
        }
        for text in [
            "2009-13-01", "2009-00-10", "2009-02-30", "2023-02-29", "2009-12-32", "2009-12-00",
            "2009-12-31 24:00", "2009-12-31 15:60", "2009-12-31 15:20:61", "2009-12-31 15:20+24:00",
            "2009-12-31 15:20+02:60", "999999999999-01-01",
        ] {
            assert_eq!(CivilTime::parse(text), Err(ParseError::OutOfRange), "Failed: '{text}'");
        }
    }

    #[test]
    fn what_is_written_reads_back() {
        let layouts = [
            DateFormat::RFC3339,
            DateFormat::RFC3339.fraction(9),
            DateFormat::RFC3339.offset(OffsetStyle::Basic),
            DateFormat::DATE_TIME.offset(OffsetStyle::Colon),
        ];
        for secs in [0, TEST_TIME, -1, -86_401, 4_102_444_800, -62_135_596_800] {
            for offset in [UtcOffset::UTC, UtcOffset::east(5, 45), UtcOffset::west(11, 0)] {
                let t = CivilTime::at(secs, offset).with_nanos(987_654_321);
                for layout in layouts {
                    let text = layout.format(t);
                    let back = CivilTime::parse(&text).unwrap_or_else(|e| panic!("'{text}': {e}"));
                    assert_eq!(back.unix_secs(), secs, "'{text}'");
                    assert_eq!(back.offset(), offset, "'{text}'");
                }
                assert_eq!(CivilTime::parse(&layouts[1].format(t)), Ok(t));
            }
        }
    }

    #[cfg(all(feature = "local", unix))]
    #[test]
    fn local_time_is_the_same_moment() {
        for secs in [0, TEST_TIME, 1_751_328_000, -86_400] {
            let offset = UtcOffset::local_at(secs);
            assert!(offset.secs().abs() <= MAX_OFFSET_SECS);
            let t = CivilTime::local(secs);
            assert_eq!(t.offset(), offset);
            assert_eq!(t.unix_secs(), secs);
        }
        let (before, now, after) = (SystemTime::now(), CivilTime::now_local(), SystemTime::now());
        assert!(now.unix_secs() >= CivilTime::from(before).unix_secs());
        assert!(now.unix_secs() <= CivilTime::from(after).unix_secs());
        assert_eq!(now.offset(), UtcOffset::local_at(now.unix_secs()));
        let _ = UtcOffset::local();
    }
}
