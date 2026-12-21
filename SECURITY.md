# Security

This repository's value is in its guarantees. A flaw in any of the following is a security
issue:

- a proof;
- a statement that doesn't mean what its documentation says;
- a gap between the Rust implementation and the specification;
- an attack the theorems claim to rule out.

## Reporting

Please report privately through GitHub's private vulnerability reporting: the **Security** tab of
this repository, then **Report a vulnerability**. Don't open a public issue for a suspected flaw.

A useful report says:
- which theorem, definition or function is involved;
- what goes wrong, ideally with a concrete counterexample (a Lean `example` or a Rust test);
- why the stated guarantee doesn't cover it.

We'll acknowledge the report, work on a fix in private, and credit you in the fix unless you'd
rather not be named.

## Scope

In scope: everything in this repository.

Out of scope: any deployment of the algorithm. The repository doesn't include deployment,
tuning or abuse-resistance layers.
