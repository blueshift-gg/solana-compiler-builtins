# Changelog

All notable changes to this project are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## Unreleased

### Added

- A compute-unit (CU) test suite (`program-test`) with per-builtin baselines in `program-test/cu/`.

### Changed

- Each builtin has its own source file under `src/{mem,int,float}/`.
- The `INLINE_*_THRESHOLD` constants (`INLINE_MEMCMP_THRESHOLD`, `INLINE_MEMCPY_THRESHOLD`, `INLINE_MEMMOVE_FORWARD_THRESHOLD`, `INLINE_MEMMOVE_BACKWARD_THRESHOLD`, `INLINE_MEMSET_THRESHOLD`) are now `pub` at the crate root (bpf only) so the test harness can read them. They are `#[doc(hidden)]` and not part of the stable API: their values and names may change in any release.
