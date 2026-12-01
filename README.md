# Time Since Epoch

A Rust library providing efficient time representation and manipulation since Unix epoch, with optional sub-second precision.

The main motivation for this struct is to halve the storage size needed for storing a timestamp (16 bytes for common types) to 8 bytes.

## Features

- **Memory Efficient**: Uses 8-byte representations for timestamps
- **No sub-second Precision**: `SecondsSinceEpoch`
- **With sub-second Precision**: `TimeSinceEpoch`
- **Conversions**: Multiple conversions implemented to/from standard Rust time types and numeric formats
- **Time deltas**: `since()` returns the elapsed time as a `Duration`; `Duration`s and plain seconds can be added to and subtracted from timestamps
- **Plain counts**: `SecondsSinceEpoch::now()`, `millis_since_epoch()` and `micros_since_epoch()` are the wall clock as a bare `u64`, `time_since_epoch()` as a `Duration`
- **Calendar Aware**: Leap years are taken into account
- **Calendar time**: `CivilTime` is a moment as a calendar reads it, in UTC or at a `UtcOffset`, before 1970 too; from and to seconds since the epoch, its parts, or a text (`parse`: ISO 8601 / RFC 3339)
- **Date layouts**: `DateFormat`, one way of writing a date and a time, built in a `const`: `2009-12-31 15:20:31`, `15:20:31.123`, `2009-12-31T17:20:31+02:00`, `2009-12-31-152031`
- **Duration layouts**: `DurationFormat`, a length of time for people, written and read back: `350ms`, `12.3s`, `3m05s`, `2h07m`, `3d14h`, `25 min ago`
- **Local time** (feature `local`): the system's time zone, daylight saving included, through `localtime_r`
- **Saturating**: Arithmetic and conversions clamp to the representable range instead of overflowing or panicking

## Installation

Add this to your `Cargo.toml`:

```toml
[dependencies]
timesince = { git = "https://github.com/Ukko-Ylijumala/timesince-rs" }
```

Cargo features:

| Feature | Default | Contents |
|---------|---------|----------|
| `serde` | yes     | `Serialize` / `Deserialize` for `SecondsSinceEpoch` and `TimeSinceEpoch` |
| `local` | no      | `UtcOffset::local_at` / `local`, `CivilTime::local` / `now_local`: the system's time zone (pulls `libc`; Unix only) |

Without either the crate has no dependencies:

```toml
[dependencies.timesince]
git = "https://github.com/Ukko-Ylijumala/timesince-rs"
default-features = false
```

## Types

### SecondsSinceEpoch

A space-efficient timestamp using `u64` for second-level precision.

```rust
use timesince::SecondsSinceEpoch;

// Create a timestamp for the current time
let now = SecondsSinceEpoch::new();

// Create from a specific timestamp 2009-12-31 15:20:31 UTC
let specific = SecondsSinceEpoch::new_from(1262272831u64);

// Get start of day (UTC)
let today = SecondsSinceEpoch::today();
```

### TimeSinceEpoch

A high-precision timestamp using `f64` for sub-second accuracy.

```rust
use timesince::TimeSinceEpoch;

// Create a high-precision current timestamp
let now = TimeSinceEpoch::new();

// Create with sub-second precision
let precise = TimeSinceEpoch::new_from(1262272831.123f64);

// Get start of current hour
let hour = TimeSinceEpoch::this_hour();
```

## Supported Conversions

Both timestamp types support conversions with:

- `std::time::SystemTime`, both ways (times before 1970 become the epoch)
- `std::time::Instant`, both ways, including instants in the future
- `u64`, `u32`, `i64`, `i32`, `f64` into a timestamp (negative values become 0), and back to the inner `u64` / `f64`

`SecondsSinceEpoch` also converts into `TimeSinceEpoch`.

Example:
```rust
use std::time::SystemTime;
use timesince::SecondsSinceEpoch;

// Convert from SystemTime
let system_time = SystemTime::now();
let sse: SecondsSinceEpoch = system_time.into();

// Convert to SystemTime
let back_to_system: SystemTime = sse.into();
```

## Time Operations

```rust
use std::time::Duration;
use timesince::SecondsSinceEpoch;

let time1 = SecondsSinceEpoch::new();
let time2 = SecondsSinceEpoch::new_from(3600u64); // 1 hour

// Addition: another timestamp, a `Duration` or plain seconds
let sum = time1 + time2;
let with_duration = time1 + Duration::from_secs(3600);
let with_seconds = time1 + 3600u64;

// Subtraction
let diff = time1 - time2;
let duration_diff = time1 - Duration::from_secs(3600);

// Get elapsed time as a `Duration` (zero for timestamps in the future)
let elapsed = duration_diff.since();
assert_eq!(with_duration.since(), Duration::ZERO);

// Arithmetic saturates instead of overflowing
assert_eq!(*(time1 - Duration::MAX), 0);
```

Adding or subtracting two timestamps gives another timestamp (the sum or difference in seconds since the epoch), not a `Duration`. A negative right-hand operand, such as `-5i64` or `-1.5f64`, counts as 0.

## Calendar Functions

```rust
use timesince::{days_in_month, year_month_day_h_m_s};

// Get year, month, day, hour, minute, second (UTC)
let (year, month, day, hour, min, sec) = year_month_day_h_m_s(1262272831);

// Check days in a specific month (handles leap years)
let days = days_in_month(2024, 2); // Returns 29 (leap year)
```

## Calendar Time and Date Layouts

`CivilTime` holds the year, month, day, hour, minute, second and nanosecond of a moment, as a clock at some offset from UTC reads it. Unlike the two timestamp types it reaches before 1970.

```rust
use timesince::{CivilTime, DateFormat, SecondsSinceEpoch, TimePart, UtcOffset};

// from seconds since the epoch: in UTC, or as a clock two hours east reads it
let utc = CivilTime::utc(1_262_272_831);
let helsinki = CivilTime::at(1_262_272_831, UtcOffset::east(2, 0));
assert_eq!(utc.to_string(), "2009-12-31 15:20:31");
assert_eq!((helsinki.hour(), helsinki.unix_secs()), (17, 1_262_272_831));

// a layout is a const: start from a preset, change what differs
const LOG: DateFormat = DateFormat::TIME.fraction(3);                       // 15:20:31.123
const MINUTES: DateFormat = DateFormat::DATE_TIME.time(TimePart::Minutes);  // 2009-12-31 15:20

assert_eq!(DateFormat::RFC3339.format(helsinki), "2009-12-31T17:20:31+02:00");
assert_eq!(DateFormat::COMPACT.format(utc), "2009-12-31-152031");
assert_eq!(MINUTES.format(SecondsSinceEpoch::new_from(1_262_272_831u64)), "2009-12-31 15:20");
assert_eq!(format!("{:>14}", LOG.display(utc)), "  15:20:31.000");

// and back: a date, or a date and a time, with or without an offset
let t = CivilTime::parse("2009-12-31T17:20:31+02:00").unwrap();
assert_eq!(t.unix_secs(), 1_262_272_831);
assert_eq!(CivilTime::parse("2009-12-31").unwrap().unix_days(), 14_609);
assert!(CivilTime::from_ymd(2023, 2, 29).is_none());
```

`DateFormat::format` and `display` take a `CivilTime`, a `SecondsSinceEpoch`, a `TimeSinceEpoch` or a `SystemTime`; the last three are written in UTC.

A `UtcOffset` is a number of seconds and knows nothing of daylight saving. With the `local` feature the system's time zone gives the offset of a moment:

```rust,ignore
use timesince::{CivilTime, DateFormat, UtcOffset};

let now = CivilTime::now_local();                       // the wall clock here
let then = CivilTime::local(1_262_272_831);             // with the offset in force then
let offset = UtcOffset::local_at(1_262_272_831);        // +02:00 in Helsinki, in winter
println!("{}", DateFormat::RFC3339.format(now));
```

## Duration Layouts

`DurationFormat` writes a `Duration` the way a status line does. Under a minute it is one number in one unit; from a minute up, whole units, the largest first. Nothing is rounded up: `59.99s` is never `60s`.

| Preset    | Writes |
|-----------|--------|
| `COMPACT` | `0s`, `45s`, `3m05s`, `2h07m`, `3d14h` |
| `PRECISE` | `812ns`, `4.10ms`, `12.3s`, then as `COMPACT` |
| `FULL`    | `250ms`, `4s`, `2h`, `1h5s`, `1d2h3m4s` |
| `AGO`     | `just now`, `25 min ago`, `9 h ago`, `3 d ago` |

```rust
use std::time::Duration;
use timesince::{DurationFormat, Precision, Unit};

const UPTIME: DurationFormat = DurationFormat::COMPACT;
const RTT: DurationFormat = DurationFormat::PRECISE.smallest(Unit::Millis);
const ETA: DurationFormat = DurationFormat::COMPACT.units(1).under("<1s");

assert_eq!(UPTIME.format_secs(309_240), "3d13h");
assert_eq!(RTT.format(Duration::from_micros(12_345)), "12.3ms");
assert_eq!(ETA.format(Duration::from_millis(400)), "<1s");
assert_eq!(UPTIME.trim(true).format_secs(180), "3m");
assert_eq!(UPTIME.largest(Unit::Hours).format_secs(180_000), "50h00m");
assert_eq!(UPTIME.precision(Precision::Fixed(1)).format(Duration::from_millis(12_340)), "12.3s");

// and back, for a timeout or an interval someone typed
assert_eq!(UPTIME.parse("1h30m"), Ok(Duration::from_secs(5400)));
assert_eq!(UPTIME.parse("1.5 hours"), Ok(Duration::from_secs(5400)));
assert_eq!(UPTIME.parse("90"), Ok(Duration::from_secs(90)));
assert_eq!(DurationFormat::AGO.parse("25 min ago"), Ok(Duration::from_secs(1500)));

// for a command line: zero is refused, and a timer's resolution kept
assert_eq!(UPTIME.parse_positive("0"), Err(timesince::ParseError::Zero));
assert_eq!(UPTIME.parse_stepped("0.0004", Duration::from_millis(1)), Ok(Duration::from_millis(1)));
```

A layout sets how many units are shown (`units`), the smallest and the largest of them, their labels, whether the lower ones are padded (`3m05s`), whether zeros at the end are left out (`trim`) or a zero unit anywhere (`skip_zero`: `1h5s`), what stands between number and label and between units, a suffix, and a text for anything shorter than the smallest unit (`under`).

## Display Formatting

Both types implement `Display` for human-readable output:

```rust
use timesince::{SecondsSinceEpoch, TimeSinceEpoch};

let sse = SecondsSinceEpoch::new_from(1262272831u64);
println!("{}", sse); // Outputs: "2009-12-31 15:20:31"

let tse = TimeSinceEpoch::new_from(1262272831.123);
println!("{}", tse); // Outputs: "2009-12-31 15:20:31.123"
```

`TimeSinceEpoch` shows milliseconds, truncated rather than rounded.

## Technical Details

- `SecondsSinceEpoch` and `TimeSinceEpoch` are UTC-based; a `CivilTime` carries the offset its fields were read at
- `CivilTime` is the proleptic Gregorian calendar over the whole of `i64` seconds either side of the epoch; a leap second (`:60`) is read as the second before it
- `DateFormat` cuts the fraction of a second and `DurationFormat` cuts everything it does not show; neither rounds up
- Negative values (and NaN, for `TimeSinceEpoch`) are converted to 0, including on deserialization; only writing through `DerefMut` bypasses this
- Arithmetic saturates: results never go below the epoch, and `SecondsSinceEpoch` stops at `u64::MAX` seconds
- Conversions to `SystemTime` and `Instant` saturate at the range the platform can represent
- `since()` returns zero for timestamps in the future
- Sub-second precision is maintained with TimeSinceEpoch; its `f64` resolves about 0.24 µs at present-day values
- `TimeSinceEpoch` ordering, equality and hashing use the IEEE 754 total order, so it works as a `BTreeMap` / `HashMap` key
- `Default` is the current time (same as `new()`), not the epoch

## Limitations

- No time zones by name: a `UtcOffset` is a fixed number of seconds; only the system's own zone can be asked (feature `local`, Unix)
- Calendar conversion of the two timestamp types (`year_month_day_h_m_s`, `Display`) saturates at the end of year 4294967295 (`u32::MAX`)
- Dates are read as ISO 8601 / RFC 3339 only, and written with numbers only: no month or weekday names
- `DurationFormat` stops at days: no weeks, months or years, and one label per unit (no `1 hour` / `2 hours`)
- Some conversions (e.g., from `Instant` and `SystemTime`) are lossy
- `Instant` conversions go through the current wall clock, so they shift if the system clock is adjusted

## Testing

The library includes test coverage for most things. Run tests with:

```bash
cargo test
```

## License

Copyright (c) 2024-2026 Mikko Tanner. All rights reserved.

License: MIT OR Apache-2.0

## Contributing

Contributions are welcome! Please feel free to submit a Pull Request.

## Version History

- 0.3.8: the wall clock as a count
    - `millis_since_epoch()` and `micros_since_epoch()`: a bare `u64` beside `SecondsSinceEpoch::now()`
- 0.3.7: durations from a command line
    - `DurationFormat::parse_positive`: `parse` that refuses no time at all, with the new `ParseError::Zero`
    - `DurationFormat::parse_stepped`: the same, rounded to a timer's resolution and never less than one step
- 0.3.6: `FULL` writes what it says
    - `DurationFormat::skip_zero`: a unit that is zero is left out wherever it stands (`1h5s`), not only at the end as `trim` has it
    - `FULL` sets it: `1h5s` where it wrote `1h0m5s`, as `nft` writes a timeout
    - one copy of the calendar arithmetic: `year_month_day_h_m_s` and `days_in_month` run on `CivilTime`'s
- 0.3.5: Time for people, both ways
    - `CivilTime`: calendar time in UTC or at a `UtcOffset`, before 1970 too, from and to seconds, parts and text (`parse`: ISO 8601 / RFC 3339)
    - `DateFormat`: date and time layouts as `const`s (`DATE_TIME`, `DATE`, `TIME`, `RFC3339`, `COMPACT`), with a fraction of the second and the offset
    - `DurationFormat`: `350ms`, `12.3s`, `3m05s`, `3d14h`, `25 min ago` as `const` layouts (`COMPACT`, `PRECISE`, `FULL`, `AGO`), and `parse` for `1h30m` / `1.5 hours`
    - new `local` feature (not in default): the system's time zone through `libc`'s `localtime_r`
    - `serde` is a feature now, on by default; without it the crate has no dependencies
- 0.3.4: Performance and robustness
    - `year_month_day_h_m_s` (and so `Display`) runs in constant time instead of looping over every year since 1970, and saturates instead of wrapping for dates past year `u32::MAX`
    - `TimeSinceEpoch` plus or minus a number adds the seconds directly instead of converting through `Duration`: faster, and without rounding to whole nanoseconds
- 0.3.3: Correctness fixes
    - Fix `TimeSinceEpoch` ordering, equality and hashing disagreeing (NaN broke sorting and `BTreeSet`s)
    - Fix panics in `since()`, arithmetic, and `SystemTime` / `Instant` conversions; these now saturate
    - Fix `TimeSinceEpoch` display printing a four-digit fraction just below a whole second
    - Clamp negative and NaN input on every `TimeSinceEpoch` path, including deserialization
    - `+=` / `-=` on `TimeSinceEpoch` treat a negative operand as 0, like `+` / `-`
    - `From<Instant>` handles future instants
    - Both types are now `Copy`
- 0.3.2: Fix fractional seconds formatting in `TimeSinceEpoch`'s `Display`
- 0.3.1: serde `Serialize` / `Deserialize` for both types
- 0.3.0: Initial library version
    - SecondsSinceEpoch
    - TimeSinceEpoch
    - Test coverage

This library started its life as a component of a larger application, but at some point it made more sense to separate the code into its own little project and here we are.
