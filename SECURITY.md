# Security

Certimesh reads mesh files that may come from anyone, so its parsers and checkers are meant to
be safe on any input: a malformed or hostile file must give an error or a verdict, never a
crash, a hang without end, memory corruption, or a wrong verdict.

## Reporting

Please report anything that breaks this privately, through GitHub's
[private vulnerability reporting](https://github.com/tacrew/certimesh/security/advisories/new),
not as a public issue. Include the file (or how to make it), the command or Blender steps,
and what happened. Examples:

- a file that crashes `certimesh`, `certimesh-rs`, the Python module, the C library or Blender;
- a file that makes either checker run out of memory or time far beyond its size;
- a verdict that contradicts the specification (`lean/Certimesh/Spec/`), in particular an OK
  for a mesh that is not, which would mean a gap in what is proved or trusted
  (see [docs/proofs.md](docs/proofs.md)).

There is one maintainer; expect an answer within a couple of weeks. Fixes go into the next
release, and the advisory is published with it.

## Supported versions

Only the latest release.
