//! ISN: one notation for continuous and discrete change. The reference reader and checker.

pub mod api;
pub mod ast;
pub mod check;
pub mod desugar;
pub mod diag;
mod editor;
pub mod lex;
pub mod num;
pub mod parse;
pub mod read;
mod semantic;
pub mod sym;

/// The package version and, when the build could determine it, the git commit it was built
/// from: `0.1.0+<40-hex commit>`, or `0.1.0` alone. `isn --version` and the language server's
/// `serverInfo.version` report it, so editors can tell which core revision they are talking to.
pub const VERSION: &str = env!("ISN_VERSION");

/// Runs `f` with room to recurse. Values are read from work lists; what still recurses (blocks
/// inside values, stream calls) grows the stack on native builds. The web has no stack to grow.
#[cfg(not(target_family = "wasm"))]
pub(crate) fn deep<T>(f: impl FnOnce() -> T) -> T {
    stacker::maybe_grow(256 * 1024, 8 * 1024 * 1024, f)
}

#[cfg(target_family = "wasm")]
pub(crate) fn deep<T>(f: impl FnOnce() -> T) -> T {
    f()
}

/// Runs the Rust example of docs/json.md as a doctest.
#[cfg(doctest)]
#[doc = include_str!("../docs/json.md")]
pub struct JsonDoc;
