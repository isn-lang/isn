# ISN language server

Build with `cargo build --release`, or download a prebuilt `isn` from the
[releases page](https://github.com/isn-lang/isn/releases) once a version is
tagged, then configure your editor to launch
`target\release\isn lsp` using stdio. The server uses LSP Content-Length
framing, UTF-16 positions and incremental document synchronization. Diagnostics
are published in document-version order and cleared on close. A leading BOM is
ignored by the core, as in `isn check`, while positions still include it.

The `initialize` result reports `serverInfo.version` as the same string as
`isn --version`: the package version and the git commit of the build, such as
`0.1.0+<40 hex digits>`, or the package version alone when the build had no git
metadata. Clients can compare the commit with the core revision they were tested
against.

The server advertises semantic tokens, hover and definition independently only
when its shared `isn::api::respond` supports each operation. Dynamic hover is
disabled until a coordinate is chosen. Set VS Code's `isn.hoverCoordinate`
to an ISN coordinate expression, such as `0` or `3/2`. Other LSP clients can
send `initializationOptions: {"hoverCoordinate":"3/2"}` or a
`workspace/didChangeConfiguration` notification with
`{"settings":{"isn":{"hoverCoordinate":"3/2"}}}`. Null or an empty string
clears the selection. Changes take effect immediately.

The shared core validates the expression in the current document; an expression
that cannot be evaluated to a number produces a warning and no dynamic hover.
Coordinate evaluation and hover readings each have a 10,000-step budget; a
coordinate that exhausts it cannot be validated. Requests run synchronously.
An expression can be valid in one document and invalid in another. Every dynamic
hover displays the selected coordinate. Definition uses the core's static definition
operation. When the client supports quick-fix literals and versioned
`documentChanges`, the server
advertises quick fixes for the core's fixes: replacing `×` or `⋅` with `*` and
`÷` with `/`, and removing a redundant second `_t`. Actions
are computed from the current open document and filtered by the requested range;
the edit includes its document version so clients can reject stale edits. If a
change is rejected or out of order, fixes are suppressed until a newer full
document replacement restores synchronization. The server does not read files
itself: editor-provided document text is the source of truth.
