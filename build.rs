//! Records the git commit the reader is built from, so `isn --version` and the language server's
//! `serverInfo.version` name the exact revision: `0.1.0+<40-hex commit>`. The commit comes from
//! `ISN_GIT_COMMIT`, then the `.cargo_vcs_info.json` Cargo writes into a packaged crate, then
//! `git` when this package is the root of its own checkout. Without any of them, as in a source
//! archive, the version is the package version alone.

use std::path::{Path, PathBuf};
use std::process::Command;

fn main() {
    let manifest =
        PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let package = std::env::var("CARGO_PKG_VERSION").expect("CARGO_PKG_VERSION");
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-env-changed=ISN_GIT_COMMIT");
    let commit = from_env()
        .or_else(|| from_vcs_info(&manifest))
        .or_else(|| from_git(&manifest));
    let version = match commit {
        Some(commit) => format!("{package}+{commit}"),
        None => package,
    };
    println!("cargo:rustc-env=ISN_VERSION={version}");
}

fn is_commit(text: &str) -> bool {
    text.len() == 40
        && text
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn from_env() -> Option<String> {
    let commit = std::env::var("ISN_GIT_COMMIT")
        .ok()?
        .trim()
        .to_ascii_lowercase();
    is_commit(&commit).then_some(commit)
}

/// `{"git":{"sha1":"…"},…}`, written by `cargo package`.
fn from_vcs_info(manifest: &Path) -> Option<String> {
    let path = manifest.join(".cargo_vcs_info.json");
    // Cargo reruns a build script on every build while a watched file is missing.
    if !path.exists() {
        return None;
    }
    println!("cargo:rerun-if-changed={}", path.display());
    let text = std::fs::read_to_string(path).ok()?;
    let rest = &text[text.find("\"sha1\"")? + "\"sha1\"".len()..];
    let rest = &rest[rest.find('"')? + 1..];
    let commit = &rest[..rest.find('"')?];
    is_commit(commit).then(|| commit.to_owned())
}

fn git(manifest: &Path, args: &[&str]) -> Option<String> {
    let output = Command::new("git")
        .args(args)
        .current_dir(manifest)
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    Some(String::from_utf8(output.stdout).ok()?.trim().to_owned())
}

fn from_git(manifest: &Path) -> Option<String> {
    // A crate vendored inside another repository must not take that repository's commit.
    let top = PathBuf::from(git(manifest, &["rev-parse", "--show-toplevel"])?);
    if std::fs::canonicalize(top).ok()? != std::fs::canonicalize(manifest).ok()? {
        return None;
    }
    // Rebuild when HEAD moves: a checkout, a commit on the branch, or a repack of the refs.
    let mut watched = vec![git(manifest, &["rev-parse", "--git-path", "HEAD"])?];
    watched.extend(git(manifest, &["rev-parse", "--git-path", "packed-refs"]));
    if let Some(branch) = git(manifest, &["symbolic-ref", "-q", "HEAD"]) {
        watched.extend(git(manifest, &["rev-parse", "--git-path", &branch]));
    }
    for path in watched {
        let path = manifest.join(path);
        if path.exists() {
            println!("cargo:rerun-if-changed={}", path.display());
        }
    }
    let commit = git(manifest, &["rev-parse", "HEAD"])?.to_ascii_lowercase();
    is_commit(&commit).then_some(commit)
}
