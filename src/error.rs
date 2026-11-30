// Copyright (c) 2026 Mikko Tanner. All rights reserved.
// License: MIT OR Apache-2.0

//! Why a text was not a date, a time or a duration.

use std::{
    error::Error,
    fmt::{self, Display, Formatter},
};

/// Why [`CivilTime::parse`](crate::CivilTime::parse) or
/// [`DurationFormat::parse`](crate::DurationFormat::parse) refused a text.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum ParseError {
    /// Nothing to read.
    Empty,
    /// Not written the way a date, a time or a duration is.
    Syntax,
    /// Written well, but no such date or time (a 13th month, an hour 24), or too large to hold.
    OutOfRange,
    /// A duration's number with a unit this layout does not know.
    UnknownUnit,
    /// No time at all, where there must be some (a timeout, an interval).
    Zero,
}

impl Display for ParseError {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        f.write_str(match self {
            ParseError::Empty => "nothing to read",
            ParseError::Syntax => "not a date, a time or a duration as they are written",
            ParseError::OutOfRange => "no such date or time, or too large",
            ParseError::UnknownUnit => "unknown unit",
            ParseError::Zero => "must be more than no time at all",
        })
    }
}

impl Error for ParseError {}
