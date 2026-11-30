// Copyright (c) 2026 Mikko Tanner. All rights reserved.
// License: MIT OR Apache-2.0

/*!
A length of time for people, written and read back: `350ms`, `12.3s`,
`3m05s`, `2h07m`, `3d14h`, `25 min ago`.

[`DurationFormat`] is one layout, built in a `const`: how many units are
shown, the smallest and the largest of them, their labels, whether the
lower ones are padded. An application names each of its layouts once:

```
use std::time::Duration;
use timesince::{DurationFormat, Unit};

const UPTIME: DurationFormat = DurationFormat::COMPACT;
const RTT: DurationFormat = DurationFormat::PRECISE.smallest(Unit::Millis);

assert_eq!(UPTIME.format_secs(309_240), "3d13h");
assert_eq!(RTT.format(Duration::from_micros(12_345)), "12.3ms");
assert_eq!(UPTIME.parse("3d13h"), Ok(Duration::from_secs(306_000)));
```
*/

use crate::ParseError;
use std::{
    fmt::{self, Display, Formatter, Write},
    time::Duration,
};

/// The units a duration is counted in, the smallest first.
const UNITS: [Unit; 7] =
    [Unit::Nanos, Unit::Micros, Unit::Millis, Unit::Seconds, Unit::Minutes, Unit::Hours, Unit::Days];

const NANOS_PER_SEC: u128 = 1_000_000_000;

/// `ns`, `µs`, `ms`, `s`, `m`, `h`, `d`.
const SHORT: [&str; 7] = ["ns", "µs", "ms", "s", "m", "h", "d"];
/// As [SHORT], with `min` for a minute: for a layout that puts a space before its labels.
const SPACED: [&str; 7] = ["ns", "µs", "ms", "s", "min", "h", "d"];

/**
What a unit may also be called in a text that is read, whatever the
layout's own labels are, in lower case. In the order of [UNITS]. A lone
`m` is a minute; `µ` is both the micro sign and the Greek letter.
*/
static ALIASES: [&[&str]; 7] = [
    &["ns", "nsec", "nsecs", "nanosecond", "nanoseconds"],
    &["µs", "μs", "us", "usec", "usecs", "microsecond", "microseconds"],
    &["ms", "msec", "msecs", "millisecond", "milliseconds"],
    &["s", "sec", "secs", "second", "seconds"],
    &["m", "min", "mins", "minute", "minutes"],
    &["h", "hr", "hrs", "hour", "hours"],
    &["d", "day", "days"],
];

/// The most units one duration is written in: days, hours, minutes and seconds.
const MAX_UNITS: u8 = 4;
/// The width a unit below the first is padded to with zeros: `3m05s`.
const PAD_WIDTH: usize = 2;

/* ######################################################################### */

/// A unit a duration is counted in.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Unit {
    Nanos,
    Micros,
    Millis,
    Seconds,
    Minutes,
    Hours,
    Days,
}

impl Unit {
    /// The unit in nanoseconds.
    pub const fn nanos(self) -> u128 {
        match self {
            Unit::Nanos => 1,
            Unit::Micros => 1_000,
            Unit::Millis => 1_000_000,
            Unit::Seconds => NANOS_PER_SEC,
            Unit::Minutes => 60 * NANOS_PER_SEC,
            Unit::Hours => 3_600 * NANOS_PER_SEC,
            Unit::Days => 86_400 * NANOS_PER_SEC,
        }
    }

    /// Its place in [UNITS] and in a layout's labels.
    const fn index(self) -> usize {
        self as usize
    }

    /// The decimals one of it has before they would be parts of a nanosecond.
    const fn max_decimals(self) -> u32 {
        match self {
            Unit::Nanos => 0,
            Unit::Micros => 3,
            Unit::Millis => 6,
            _ => 9,
        }
    }
}

/// The digits of a duration written in one unit: `12.3s`, `350ms`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Precision {
    /// This many after the decimal point: `Fixed(1)` is `0.3s`, `12.3s`.
    Fixed(u8),
    /// This many in all, the whole part never cut: `Significant(3)` is `1.23s`, `12.3s`, `350ms`.
    Significant(u8),
}

impl Precision {
    /// The decimals a number with this whole part is written with.
    fn decimals(self, whole: u128) -> u32 {
        match self {
            Precision::Fixed(n) => u32::from(n),
            Precision::Significant(n) => {
                let digits: u32 = whole.checked_ilog10().map_or(1, |log| log + 1);
                u32::from(n).saturating_sub(digits)
            }
        }
    }
}

/* ######################################################################### */

/**
One way of writing a length of time, and of reading it back.

A duration under a minute is one number in one unit, with the layout's
[precision](Self::precision): `350ms`, `12.3s`. From a minute up it is
whole units, the largest first and as many as [units](Self::units) says:
`3m05s`, `2h07m`, `3d14h`. Nothing is rounded up: what is written is what
has passed in full, as a clock shows it, so `59.99s` is never `60s`.

| Preset    | Writes |
|-----------|--------|
| `COMPACT` | `0s`, `45s`, `3m05s`, `2h07m`, `3d14h`: whole seconds, two units |
| `PRECISE` | `812ns`, `4.10ms`, `12.3s`, then as `COMPACT`: three digits under a minute |
| `FULL`    | `250ms`, `4s`, `1d2h3m4s`, `2h`, `1h5s`: every unit that is not zero |
| `AGO`     | `just now`, `25 min ago`, `9 h ago`, `3 d ago` |

Every setter is `const` and returns the changed copy.

```
use std::time::Duration;
use timesince::{DurationFormat, Unit};

assert_eq!(DurationFormat::COMPACT.format_secs(185), "3m05s");
assert_eq!(DurationFormat::COMPACT.trim(true).format_secs(180), "3m");
assert_eq!(DurationFormat::COMPACT.largest(Unit::Hours).format_secs(180_000), "50h00m");
assert_eq!(DurationFormat::PRECISE.format(Duration::from_millis(12_340)), "12.3s");
assert_eq!(DurationFormat::FULL.format_secs(93_784), "1d2h3m4s");
assert_eq!(DurationFormat::AGO.format_secs(1500), "25 min ago");

assert_eq!(DurationFormat::COMPACT.parse("1h30m"), Ok(Duration::from_secs(5400)));
assert_eq!(DurationFormat::COMPACT.parse("1.5 hours"), Ok(Duration::from_secs(5400)));
```
*/
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DurationFormat {
    labels: [&'static str; 7],
    units: u8,
    pad: bool,
    trim: bool,
    skip_zero: bool,
    sep: &'static str,
    join: &'static str,
    smallest: Unit,
    largest: Unit,
    precision: Precision,
    suffix: &'static str,
    under: Option<&'static str>,
}

impl DurationFormat {
    /// Whole seconds, two units, the second one padded: `0s`, `45s`, `3m05s`, `2h07m`, `3d14h`.
    pub const COMPACT: DurationFormat = DurationFormat {
        labels: SHORT,
        units: 2,
        pad: true,
        trim: false,
        skip_zero: false,
        sep: "",
        join: "",
        smallest: Unit::Seconds,
        largest: Unit::Days,
        precision: Precision::Fixed(0),
        suffix: "",
        under: None,
    };

    /**
    Three digits under a minute, down to nanoseconds, then as
    [COMPACT](Self::COMPACT): `812ns`, `4.10ms`, `1.23s`, `12.3s`, `3m05s`.
    For a latency or a round trip; `.smallest(Unit::Millis)` where nothing
    shorter means anything.
    */
    pub const PRECISE: DurationFormat = DurationFormat::COMPACT
        .smallest(Unit::Nanos)
        .precision(Precision::Significant(3));

    /// Every unit that is not zero, down to seconds, and milliseconds under one:
    /// `250ms`, `4s`, `2h`, `1h5s`, `1d2h3m4s`. As `nft` writes a timeout.
    pub const FULL: DurationFormat = DurationFormat::COMPACT
        .units(MAX_UNITS)
        .pad(false)
        .trim(true)
        .skip_zero(true)
        .smallest(Unit::Millis)
        .under("0s");

    /// How long ago, in one unit: `just now` under a minute, then `25 min ago`, `9 h ago`, `3 d ago`.
    pub const AGO: DurationFormat = DurationFormat::COMPACT
        .labels(SPACED)
        .units(1)
        .sep(" ")
        .smallest(Unit::Minutes)
        .suffix(" ago")
        .under("just now");

    /// The label of each unit, from nanoseconds to days.
    #[must_use]
    pub const fn labels(mut self, labels: [&'static str; 7]) -> Self {
        self.labels = labels;
        self
    }

    /// The label of one unit, the others as they are: `.label(Unit::Minutes, "min")`.
    #[must_use]
    pub const fn label(mut self, unit: Unit, label: &'static str) -> Self {
        self.labels[unit.index()] = label;
        self
    }

    /// How many units a duration of a minute or more is written in, 1 to 4: `3d`, `3d14h`, `3d14h07m`.
    #[must_use]
    pub const fn units(mut self, units: u8) -> Self {
        self.units = if units == 0 {
            1
        } else if units > MAX_UNITS {
            MAX_UNITS
        } else {
            units
        };
        self
    }

    /// Whether a unit after the first is padded to two digits (`3m05s`), so a
    /// duration that ticks does not change its width every ten seconds.
    #[must_use]
    pub const fn pad(mut self, pad: bool) -> Self {
        self.pad = pad;
        self
    }

    /// Whether what is zero at the end is left out: `3m` for `3m00s`, `4.1s` for `4.10s`.
    #[must_use]
    pub const fn trim(mut self, trim: bool) -> Self {
        self.trim = trim;
        self
    }

    /// Whether a unit that is zero is left out wherever it stands, not only at the
    /// end as [trim](Self::trim) has it: `1h5s` for `1h0m5s`. The first unit always stays.
    #[must_use]
    pub const fn skip_zero(mut self, skip: bool) -> Self {
        self.skip_zero = skip;
        self
    }

    /// What stands between a number and its label: nothing, or a space.
    #[must_use]
    pub const fn sep(mut self, sep: &'static str) -> Self {
        self.sep = sep;
        self
    }

    /// What stands between one unit and the next: nothing, or a space.
    #[must_use]
    pub const fn join(mut self, join: &'static str) -> Self {
        self.join = join;
        self
    }

    /**
    The smallest unit shown. A shorter duration is written in it all the
    same, as `0s`, or with the decimals the [precision](Self::precision)
    gives (`0.40ms`), unless [under](Self::under) has a text for it.
    */
    #[must_use]
    pub const fn smallest(mut self, unit: Unit) -> Self {
        self.smallest = unit;
        self
    }

    /// The largest unit shown, which then counts past its usual end: `50h00m` with hours.
    #[must_use]
    pub const fn largest(mut self, unit: Unit) -> Self {
        self.largest = unit;
        self
    }

    /// The digits of a duration under a minute, which is written in one unit.
    #[must_use]
    pub const fn precision(mut self, precision: Precision) -> Self {
        self.precision = precision;
        self
    }

    /// What follows every duration, e.g. ` ago`.
    #[must_use]
    pub const fn suffix(mut self, suffix: &'static str) -> Self {
        self.suffix = suffix;
        self
    }

    /// What is written, alone and without the suffix, for a duration shorter than
    /// the [smallest](Self::smallest) unit: `just now`, `<1s`, `0s`.
    #[must_use]
    pub const fn under(mut self, text: &'static str) -> Self {
        self.under = Some(text);
        self
    }

    /* ===== duration to text ===== */

    /// `d` as text.
    pub fn format(&self, d: Duration) -> String {
        let mut out = String::new();
        // writing into a String cannot fail
        let _ = self.write(d.as_nanos(), &mut out);
        out
    }

    /// So many whole seconds as text.
    pub fn format_secs(&self, secs: u64) -> String {
        self.format(Duration::from_secs(secs))
    }

    /// So many seconds as text; nothing for a negative count or NaN, all there is for one too large.
    pub fn format_secs_f64(&self, secs: f64) -> String {
        self.format(crate::duration_from_secs_f64(secs))
    }

    /**
    `d` as something to print, for `format!` and `write!` without a
    `String` in between. A width and an alignment are honoured:

    ```
    use timesince::DurationFormat;
    use std::time::Duration;
    let up = DurationFormat::COMPACT.display(Duration::from_secs(185));
    assert_eq!(format!("{up:>8}"), "   3m05s");
    ```
    */
    pub fn display(&self, d: Duration) -> Spanned {
        Spanned { how: *self, nanos: d.as_nanos() }
    }

    /// The unit a duration starts in: the largest one it fills, within the layout's bounds.
    fn leading(&self, nanos: u128) -> Unit {
        let largest: Unit = self.largest.max(self.smallest);
        UNITS
            .into_iter()
            .rev()
            .find(|u| *u <= largest && (*u == self.smallest || nanos >= u.nanos()))
            .unwrap_or(self.smallest)
    }

    fn write(&self, nanos: u128, out: &mut impl Write) -> fmt::Result {
        if let Some(text) = self.under {
            if nanos < self.smallest.nanos() {
                return out.write_str(text);
            }
        }
        let lead: Unit = self.leading(nanos);
        if nanos == 0 {
            // nothing has no decimals to show
            write!(out, "0{}{}", self.sep, self.labels[lead.max(Unit::Seconds.min(self.largest)).index()])?;
        } else if lead <= Unit::Seconds {
            self.write_one(nanos, lead, out)?;
        } else {
            self.write_units(nanos, lead, out)?;
        }
        out.write_str(self.suffix)
    }

    /// A duration under a minute: one number in `unit`, with the layout's precision.
    fn write_one(&self, nanos: u128, unit: Unit, out: &mut impl Write) -> fmt::Result {
        let whole: u128 = nanos / unit.nanos();
        let decimals: u32 = self.precision.decimals(whole).min(unit.max_decimals());
        // integers all the way: the fraction is cut where it is written, never rounded up
        let scale: u128 = 10u128.pow(decimals);
        let fraction: u128 = nanos % unit.nanos() * scale / unit.nanos();

        write!(out, "{whole}")?;
        if decimals > 0 {
            let digits: String = format!("{fraction:0width$}", width = decimals as usize);
            let digits: &str = if self.trim { digits.trim_end_matches('0') } else { &digits };
            if !digits.is_empty() {
                write!(out, ".{digits}")?;
            }
        }
        write!(out, "{}{}", self.sep, self.labels[unit.index()])
    }

    /// A duration of a minute or more: whole units from `lead` down, as many as the layout shows.
    fn write_units(&self, nanos: u128, lead: Unit, out: &mut impl Write) -> fmt::Result {
        let lowest: Unit = self.smallest.max(Unit::Seconds);
        let mut rest: u128 = nanos;
        let mut shown: Vec<(u128, Unit)> = Vec::with_capacity(MAX_UNITS as usize);
        for unit in UNITS.into_iter().rev() {
            if unit > lead || unit < lowest || shown.len() >= usize::from(self.units) {
                continue;
            }
            shown.push((rest / unit.nanos(), unit));
            rest %= unit.nanos();
        }
        if self.skip_zero {
            // the first is the unit the duration starts in: it stays, zero or not
            let mut at: usize = 0;
            shown.retain(|(count, _)| {
                at += 1;
                at == 1 || *count != 0
            });
        } else if self.trim {
            while shown.len() > 1 && shown.last().is_some_and(|(count, _)| *count == 0) {
                shown.pop();
            }
        }

        for (i, (count, unit)) in shown.iter().enumerate() {
            if i > 0 {
                out.write_str(self.join)?;
            }
            match i > 0 && self.pad {
                true => write!(out, "{count:0PAD_WIDTH$}")?,
                false => write!(out, "{count}")?,
            }
            write!(out, "{}{}", self.sep, self.labels[unit.index()])?;
        }
        Ok(())
    }

    /* ===== text to duration ===== */

    /**
    The duration a text stands for: what [format](Self::format) wrote, or
    what someone typed for a timeout or an interval.

    - numbers with their units, one after another: `1h30m`, `3m05s`,
      `1d 2h 3m 4s`, with or without spaces
    - a fraction on any of them: `1.5h`, `0.25 s`
    - a unit by this layout's label or by its usual names, in any case:
      `90s`, `90 sec`, `90 seconds`, `5 min`, `2 hrs`, `250us`
    - a number without a unit, alone or at the end, is seconds: `90`, `1m30`
    - with or without the layout's [suffix](Self::suffix); and its
      [under](Self::under) text is no time at all

    A part smaller than a nanosecond is cut.

    # Errors
    [`ParseError::Empty`] for nothing, [`ParseError::Syntax`] for a text
    not written so, [`ParseError::UnknownUnit`] for a unit that is none,
    [`ParseError::OutOfRange`] for more than a `Duration` holds.

    ```
    use std::time::Duration;
    use timesince::{DurationFormat, ParseError};
    assert_eq!(DurationFormat::COMPACT.parse("2h07m"), Ok(Duration::from_secs(7620)));
    assert_eq!(DurationFormat::AGO.parse("25 min ago"), Ok(Duration::from_secs(1500)));
    assert_eq!(DurationFormat::COMPACT.parse("5 parsecs"), Err(ParseError::UnknownUnit));
    ```
    */
    pub fn parse(&self, text: &str) -> Result<Duration, ParseError> {
        let text: &str = text.trim();
        if self.under.is_some_and(|u| !u.is_empty() && u.eq_ignore_ascii_case(text)) {
            return Ok(Duration::ZERO);
        }
        let text: &str = strip_suffix_ignore_case(text, self.suffix.trim()).unwrap_or(text).trim_end();
        if text.is_empty() {
            return Err(ParseError::Empty);
        }

        let mut rest: &str = text;
        let mut total: u128 = 0;
        while !rest.is_empty() {
            let digits: usize = rest.find(|c: char| !c.is_ascii_digit() && c != '.').unwrap_or(rest.len());
            let (number, after) = rest.split_at(digits);
            let after: &str = after.trim_start();
            let label_len: usize = after
                .find(|c: char| c.is_ascii_digit() || c == '.' || c.is_whitespace())
                .unwrap_or(after.len());
            let (label, after) = after.split_at(label_len);
            rest = after.trim_start();

            let unit: Unit = match label {
                // only the last number may come without its unit
                "" if rest.is_empty() => Unit::Seconds,
                "" => return Err(ParseError::Syntax),
                _ => self.unit_of(label).ok_or(ParseError::UnknownUnit)?,
            };
            total = total
                .checked_add(nanos_of(number, unit)?)
                .ok_or(ParseError::OutOfRange)?;
        }

        duration_of(total)
    }

    /**
    [parse](Self::parse) for a time there must be some of: a timeout, an
    interval, a delay. Made for a command line, where `0` (or the
    layout's [under](Self::under) text) would be a socket that never
    waits or a ticker that never rests.

    # Errors
    [`ParseError::Zero`] for no time at all, and those of
    [parse](Self::parse).

    ```
    use std::time::Duration;
    use timesince::{DurationFormat, ParseError};
    const F: DurationFormat = DurationFormat::COMPACT;
    assert_eq!(F.parse_positive("0.5"), Ok(Duration::from_millis(500)));
    assert_eq!(F.parse_positive("0"), Err(ParseError::Zero));
    ```
    */
    pub fn parse_positive(&self, text: &str) -> Result<Duration, ParseError> {
        match self.parse(text)? {
            Duration::ZERO => Err(ParseError::Zero),
            d => Ok(d),
        }
    }

    /**
    [parse_positive](Self::parse_positive), rounded to the nearest whole
    number of `step`s and never less than one: what a timer of that
    resolution can keep. A text too small to round to a step is one step,
    not none. A `step` of zero rounds nothing.

    # Errors
    As [parse_positive](Self::parse_positive).

    ```
    use std::time::Duration;
    use timesince::DurationFormat;
    const MS: Duration = Duration::from_millis(1);
    const F: DurationFormat = DurationFormat::COMPACT;
    assert_eq!(F.parse_stepped("0.2504", MS), Ok(Duration::from_millis(250)));
    assert_eq!(F.parse_stepped("0.0001", MS), Ok(MS));
    assert_eq!(F.parse_stepped("1m30", MS), Ok(Duration::from_secs(90)));
    ```
    */
    pub fn parse_stepped(&self, text: &str, step: Duration) -> Result<Duration, ParseError> {
        let d: Duration = self.parse_positive(text)?;
        let step: u128 = step.as_nanos();
        if step == 0 {
            return Ok(d);
        }
        let steps: u128 = d.as_nanos().checked_add(step / 2).ok_or(ParseError::OutOfRange)? / step;
        duration_of(steps.max(1).checked_mul(step).ok_or(ParseError::OutOfRange)?)
    }

    /// The unit a label names: by this layout's labels first, then by [ALIASES].
    fn unit_of(&self, label: &str) -> Option<Unit> {
        let own = self
            .labels
            .iter()
            .position(|l| !l.is_empty() && l.trim().eq_ignore_ascii_case(label));
        own.or_else(|| {
            let lower: String = label.to_lowercase();
            ALIASES.iter().position(|names| names.contains(&lower.as_str()))
        })
        .map(|idx| UNITS[idx])
    }
}

/// So many nanoseconds as a [Duration], when it holds them.
fn duration_of(nanos: u128) -> Result<Duration, ParseError> {
    let secs: u64 = u64::try_from(nanos / NANOS_PER_SEC).map_err(|_| ParseError::OutOfRange)?;
    Ok(Duration::new(secs, (nanos % NANOS_PER_SEC) as u32))
}

/// A number of a unit, as it is written (`90`, `1.5`, `.25`), in nanoseconds.
fn nanos_of(number: &str, unit: Unit) -> Result<u128, ParseError> {
    let (whole, fraction) = number.split_once('.').unwrap_or((number, ""));
    if (whole.is_empty() && fraction.is_empty()) || fraction.contains('.') {
        return Err(ParseError::Syntax);
    }
    let digits = |s: &str| match s {
        "" => Ok(0),
        _ => s.parse::<u128>().map_err(|_| ParseError::OutOfRange),
    };
    let whole: u128 = digits(whole)?.checked_mul(unit.nanos()).ok_or(ParseError::OutOfRange)?;

    // no more of a fraction than a unit has nanoseconds for: 14 digits for a day
    let kept: &str = &fraction[..fraction.len().min(MAX_FRACTION_DIGITS)];
    let part: u128 = digits(kept)? * unit.nanos() / 10u128.pow(kept.len() as u32);
    whole.checked_add(part).ok_or(ParseError::OutOfRange)
}

/// The digits of a fraction that can still matter: a day is under 10^14 ns.
const MAX_FRACTION_DIGITS: usize = 14;

/// `s` without `suffix` at its end, whatever the case of either; `None` if it does not end so.
fn strip_suffix_ignore_case<'s>(s: &'s str, suffix: &str) -> Option<&'s str> {
    let at: usize = s.len().checked_sub(suffix.len())?;
    // `get`: a suffix length that lands inside a character is no match
    s.get(at..)
        .filter(|tail| !suffix.is_empty() && tail.eq_ignore_ascii_case(suffix))
        .map(|_| &s[..at])
}

/* ######################################################################### */

/// A duration in a [`DurationFormat`], printed by `Display`. From [`DurationFormat::display`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Spanned {
    how: DurationFormat,
    nanos: u128,
}

impl Display for Spanned {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        if f.width().is_none() {
            return self.how.write(self.nanos, f);
        }
        let mut text = String::new();
        self.how.write(self.nanos, &mut text)?;
        f.pad(&text)
    }
}

/* ######################################################################### */

#[cfg(test)]
mod tests {
    use super::*;

    const MIN: u64 = 60;
    const HOUR: u64 = 3600;
    const DAY: u64 = 86_400;

    fn ns(n: u64) -> Duration {
        Duration::from_nanos(n)
    }

    #[test]
    fn compact() {
        let f = DurationFormat::COMPACT;
        for (secs, expected) in [
            (0, "0s"),
            (45, "45s"),
            (59, "59s"),
            (60, "1m00s"),
            (185, "3m05s"),
            (HOUR - 1, "59m59s"),
            (HOUR, "1h00m"),
            (2 * HOUR + 7 * MIN + 59, "2h07m"),
            (DAY - 1, "23h59m"),
            (3 * DAY + 14 * HOUR + 59 * MIN, "3d14h"),
            (412 * DAY + 3 * HOUR, "412d03h"),
        ] {
            assert_eq!(f.format_secs(secs), expected, "Failed: {secs}");
        }
        // whole seconds: what has not passed in full is not shown
        assert_eq!(f.format(Duration::from_millis(999)), "0s");
        assert_eq!(f.format(Duration::from_millis(59_999)), "59s");
        assert_eq!(f.format(Duration::MAX), "213503982334601d07h");
    }

    #[test]
    fn precise() {
        let f = DurationFormat::PRECISE;
        for (d, expected) in [
            (ns(0), "0s"),
            (ns(812), "812ns"),
            (ns(1_000), "1.00µs"),
            (ns(81_234), "81.2µs"),
            (ns(4_109_000), "4.10ms"),
            (ns(350_000_000), "350ms"),
            (ns(999_999_999), "999ms"), // not "1000ms", and not yet a second
            (ns(1_234_000_000), "1.23s"),
            (ns(12_340_000_000), "12.3s"),
            (ns(59_999_000_000), "59.9s"), // not "60.0s"
            (ns(60_000_000_000), "1m00s"),
            (Duration::from_secs(2 * HOUR + 7 * MIN), "2h07m"),
        ] {
            assert_eq!(f.format(d), expected, "Failed: {d:?}");
        }
        let rtt = f.smallest(Unit::Millis);
        assert_eq!(rtt.format(ns(400_000)), "0.40ms");
        assert_eq!(rtt.format(ns(12_345_000)), "12.3ms");
        assert_eq!(rtt.format(ns(0)), "0s");
        assert_eq!(rtt.trim(true).format(ns(4_100_000_000)), "4.1s");
        assert_eq!(rtt.trim(true).format(ns(4_000_000_000)), "4s");
        assert_eq!(rtt.under("<1ms").format(ns(400_000)), "<1ms");

        // mping-rs: no decimals on milliseconds, one on seconds
        let fixed = DurationFormat::COMPACT.precision(Precision::Fixed(1));
        assert_eq!(fixed.format(Duration::from_millis(12_340)), "12.3s");
        assert_eq!(fixed.format(Duration::from_millis(340)), "0.3s");
        // a nanosecond has no decimals, whatever is asked for
        assert_eq!(f.precision(Precision::Fixed(9)).format(ns(5)), "5ns");
        assert_eq!(f.precision(Precision::Fixed(9)).format(ns(5_000)), "5.000µs");
        assert_eq!(f.precision(Precision::Fixed(200)).format(ns(1_500_000_000)), "1.500000000s");
        assert_eq!(f.precision(Precision::Significant(0)).format(ns(1_500_000_000)), "1s");
    }

    #[test]
    fn full() {
        let f = DurationFormat::FULL;
        for (d, expected) in [
            (Duration::ZERO, "0s"),
            (ns(400_000), "0s"),
            (Duration::from_millis(250), "250ms"),
            (Duration::from_secs(4), "4s"),
            (Duration::from_secs(2 * HOUR), "2h"),
            (Duration::from_secs(2 * HOUR + 5), "2h5s"),
            (Duration::from_secs(DAY + 3 * MIN), "1d3m"),
            (Duration::from_secs(DAY + 4), "1d4s"),
            (Duration::from_secs(DAY + 2 * HOUR + 3 * MIN + 4), "1d2h3m4s"),
            (Duration::from_secs(DAY), "1d"),
        ] {
            assert_eq!(f.format(d), expected, "Failed: {d:?}");
        }
        assert_eq!(f.join(" ").format_secs(DAY + 2 * HOUR + 3 * MIN + 4), "1d 2h 3m 4s");
        assert_eq!(f.join(" ").format_secs(DAY + 4), "1d 4s");
    }

    #[test]
    fn skip_zero() {
        let f = DurationFormat::COMPACT.units(4);
        assert_eq!(f.format_secs(2 * HOUR + 5), "2h00m05s");
        assert_eq!(f.trim(true).format_secs(2 * HOUR + 5), "2h00m05s");
        assert_eq!(f.trim(true).format_secs(2 * HOUR), "2h");
        // what is left keeps its padding
        assert_eq!(f.skip_zero(true).format_secs(2 * HOUR + 5), "2h05s");
        assert_eq!(f.skip_zero(true).format_secs(2 * HOUR), "2h");
        assert_eq!(f.skip_zero(true).format_secs(DAY + 3 * MIN + 4), "1d03m04s");
        // only the units a layout shows are looked at: the seconds are past the two of COMPACT
        assert_eq!(DurationFormat::COMPACT.skip_zero(true).format_secs(2 * HOUR + 5), "2h");
        // a first unit that is zero stays: there is nothing else to write
        let hours = DurationFormat::COMPACT.smallest(Unit::Hours).skip_zero(true);
        assert_eq!(hours.format_secs(5 * MIN), "0h");
    }

    #[test]
    fn ago() {
        let f = DurationFormat::AGO;
        for (secs, expected) in [
            (0, "just now"),
            (59, "just now"),
            (60, "1 min ago"),
            (25 * MIN + 30, "25 min ago"),
            (9 * HOUR + 59 * MIN, "9 h ago"),
            (3 * DAY + 23 * HOUR, "3 d ago"),
        ] {
            assert_eq!(f.format_secs(secs), expected, "Failed: {secs}");
        }
        // squawk's: seconds too, no space
        let short = DurationFormat::COMPACT.suffix(" ago");
        assert_eq!(short.format_secs(12), "12s ago");
        assert_eq!(short.format_secs(185), "3m05s ago");
    }

    #[test]
    fn bounds_and_labels() {
        let f = DurationFormat::COMPACT;
        assert_eq!(f.largest(Unit::Hours).format_secs(50 * HOUR), "50h00m");
        assert_eq!(f.largest(Unit::Seconds).format_secs(3725), "3725s");
        assert_eq!(f.largest(Unit::Minutes).format_secs(3725), "62m05s");
        // a largest unit below the smallest: the smallest it is
        assert_eq!(f.smallest(Unit::Hours).largest(Unit::Seconds).format_secs(3 * HOUR), "3h");
        assert_eq!(f.smallest(Unit::Hours).format_secs(90), "0h");
        assert_eq!(f.smallest(Unit::Hours).format_secs(0), "0h");
        assert_eq!(f.smallest(Unit::Minutes).format_secs(3 * DAY + 5 * MIN + 59), "3d00h");

        assert_eq!(f.units(1).format_secs(3 * DAY + 14 * HOUR), "3d");
        assert_eq!(f.units(3).format_secs(3 * DAY + 14 * HOUR + 7 * MIN), "3d14h07m");
        assert_eq!(f.units(0).format_secs(185), "3m");
        assert_eq!(f.units(200).format_secs(DAY + 61), "1d00h01m01s");
        assert_eq!(f.trim(true).format_secs(180), "3m");
        assert_eq!(f.trim(true).format_secs(DAY), "1d");
        assert_eq!(f.pad(false).format_secs(185), "3m5s");
        assert_eq!(f.sep(" ").join(", ").format_secs(185), "3 m, 05 s");
        assert_eq!(f.label(Unit::Minutes, "min").label(Unit::Seconds, "sec").join(" ").format_secs(185), "3min 05sec");

        assert_eq!(f.format_secs_f64(185.9), "3m05s");
        assert_eq!(f.format_secs_f64(-5.0), "0s");
        assert_eq!(f.format_secs_f64(f64::NAN), "0s");
        assert_eq!(f.format_secs_f64(f64::INFINITY), f.format(Duration::MAX));
    }

    #[test]
    fn display_pads() {
        let f = DurationFormat::COMPACT;
        let d = Duration::from_secs(185);
        assert_eq!(format!("{}", f.display(d)), "3m05s");
        assert_eq!(format!("{:>8}|", f.display(d)), "   3m05s|");
        assert_eq!(format!("{:<8}|", f.display(d)), "3m05s   |");
        assert_eq!(f.display(d).to_string(), f.format(d));
    }

    #[test]
    fn parse_ok() {
        let f = DurationFormat::COMPACT;
        for (text, expected) in [
            ("0", Duration::ZERO),
            ("0s", Duration::ZERO),
            ("90", Duration::from_secs(90)),
            ("90s", Duration::from_secs(90)),
            ("90 sec", Duration::from_secs(90)),
            ("90 Seconds", Duration::from_secs(90)),
            ("3m05s", Duration::from_secs(185)),
            ("3m5", Duration::from_secs(185)),
            ("  1h30m  ", Duration::from_secs(5400)),
            ("1.5h", Duration::from_secs(5400)),
            ("1.5 hours", Duration::from_secs(5400)),
            ("2 hrs 7 min", Duration::from_secs(7620)),
            ("1d 2h 3m 4s", Duration::from_secs(DAY + 2 * HOUR + 3 * MIN + 4)),
            ("1D2H", Duration::from_secs(DAY + 2 * HOUR)),
            ("5 min", Duration::from_secs(300)),
            (".25s", Duration::from_millis(250)),
            ("250ms", Duration::from_millis(250)),
            ("250 MS", Duration::from_millis(250)),
            ("250us", Duration::from_micros(250)),
            ("250µs", Duration::from_micros(250)),
            ("250μs", Duration::from_micros(250)),
            ("812ns", ns(812)),
            ("1.0000000019s", ns(1_000_000_001)),
            ("30s 30s", Duration::from_secs(60)),
            ("213503982334601d", Duration::from_secs(213_503_982_334_601 * DAY)),
        ] {
            assert_eq!(f.parse(text), Ok(expected), "Failed: '{text}'");
        }
        assert_eq!(DurationFormat::AGO.parse("25 min ago"), Ok(Duration::from_secs(1500)));
        assert_eq!(DurationFormat::AGO.parse("25 min"), Ok(Duration::from_secs(1500)));
        assert_eq!(DurationFormat::AGO.parse("Just Now"), Ok(Duration::ZERO));
        assert_eq!(DurationFormat::AGO.parse("3 D AGO"), Ok(Duration::from_secs(3 * DAY)));
        // a layout's own labels are read before the usual names
        let own = f.label(Unit::Minutes, "'").label(Unit::Seconds, "\"");
        assert_eq!(own.parse("3'05\""), Ok(Duration::from_secs(185)));
        assert_eq!(own.parse("3m05s"), Ok(Duration::from_secs(185)));
    }

    #[test]
    fn parse_for_a_command_line() {
        const MS: Duration = Duration::from_millis(1);
        let f = DurationFormat::COMPACT;
        assert_eq!(f.parse_positive("90"), Ok(Duration::from_secs(90)));
        for text in ["0", "0.0", "0s", "0h0m"] {
            assert_eq!(f.parse_positive(text), Err(ParseError::Zero), "Failed: '{text}'");
            assert_eq!(f.parse_stepped(text, MS), Err(ParseError::Zero), "Failed: '{text}'");
        }
        // the text for no time is no time
        assert_eq!(DurationFormat::AGO.under("now").parse_positive("now"), Err(ParseError::Zero));
        assert!(f.parse_positive("-1").is_err());
        // to the nearest step, halves up, never none
        assert_eq!(f.parse_stepped("1.5", MS), Ok(Duration::from_millis(1500)));
        assert_eq!(f.parse_stepped("0.0014", MS), Ok(MS));
        assert_eq!(f.parse_stepped("0.0015", MS), Ok(2 * MS));
        assert_eq!(f.parse_stepped("0.000000001", MS), Ok(MS));
        assert_eq!(f.parse_stepped("7", Duration::from_secs(5)), Ok(Duration::from_secs(5)));
        assert_eq!(f.parse_stepped("8", Duration::from_secs(5)), Ok(Duration::from_secs(10)));
        assert_eq!(f.parse_stepped("0.3", Duration::ZERO), Ok(Duration::from_millis(300)));
        // a step that does not fit after rounding up
        assert_eq!(f.parse_stepped("18446744073709551615", Duration::from_secs(2)), Err(ParseError::OutOfRange));
    }

    #[test]
    fn parse_err() {
        let f = DurationFormat::COMPACT;
        assert_eq!(f.parse(""), Err(ParseError::Empty));
        assert_eq!(f.parse("   "), Err(ParseError::Empty));
        assert_eq!(DurationFormat::AGO.parse(" ago"), Err(ParseError::Empty));
        for text in ["s", "h30m", "1.2.3s", ".s", "1 2 3", "30 15s", "-5s", "+5s", "1h-30m"] {
            assert!(
                matches!(f.parse(text), Err(ParseError::Syntax | ParseError::UnknownUnit)),
                "Failed: '{text}' -> {:?}",
                f.parse(text)
            );
        }
        for text in ["5 parsecs", "5x", "3mm", "1h30q", "5 ago", "5 µ"] {
            assert_eq!(f.parse(text), Err(ParseError::UnknownUnit), "Failed: '{text}'");
        }
        for text in ["213503982334602d", "99999999999999999999999999999999999999999s", "18446744073709551616"] {
            assert_eq!(f.parse(text), Err(ParseError::OutOfRange), "Failed: '{text}'");
        }
        assert_eq!(f.parse("18446744073709551615"), Ok(Duration::from_secs(u64::MAX)));
    }

    #[test]
    fn what_is_written_reads_back() {
        let layouts = [
            DurationFormat::COMPACT,
            DurationFormat::COMPACT.units(4),
            DurationFormat::FULL,
            DurationFormat::FULL.join(" "),
            DurationFormat::COMPACT.sep(" ").join(" ").suffix(" ago"),
        ];
        for layout in layouts {
            for secs in [0, 1, 59, 60, 185, HOUR, HOUR + 1, DAY - 1, DAY, DAY + 7, 3 * DAY + 14 * HOUR + 7 * MIN + 9] {
                let text = layout.format_secs(secs);
                let back = layout.parse(&text).unwrap_or_else(|e| panic!("'{text}': {e}"));
                // nothing is rounded up, so what reads back is never more
                assert!(back.as_secs() <= secs, "{secs} -> '{text}' -> {back:?}");
                if layout.units == MAX_UNITS {
                    assert_eq!(back.as_secs(), secs, "'{text}'");
                }
            }
        }
        for nanos in [1, 812, 81_234, 4_109_000, 350_000_000, 12_340_000_000] {
            let text = DurationFormat::PRECISE.format(ns(nanos));
            let back = DurationFormat::PRECISE.parse(&text).unwrap_or_else(|e| panic!("'{text}': {e}"));
            assert!(back <= ns(nanos) && back.as_nanos() * 100 >= u128::from(nanos) * 99, "'{text}' -> {back:?}");
        }
    }
}
