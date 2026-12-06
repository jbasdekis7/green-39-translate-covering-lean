# Attribution and license notice

## Left to Solve and the formal statement

[Left to Solve](https://lefttosolve.com)

Copyright 2026 Guillaume Baud and the Left to Solve contributors.

LeftToSolve publishes Lean contributions under the Apache License, Version 2.0. The submitted proof in this archive is byte-for-byte the file contributed by **@jbasdekis7** and merged in PR #205595. Its header credits Jordan and @alecsphys. The statement it imports is copyright 2026 The Formal Conjectures Authors and is licensed under Apache 2.0. The same license accompanies this archive's original contributions, subject to the third-party provenance below. [License text](LICENSE) · [Upstream NOTICE](https://github.com/lefttosolve2/open-math-agents/blob/c70e741b19106c9e4910a52525dc00bef7933e9f/NOTICE) · [Contribution terms](https://github.com/lefttosolve2/open-math-agents/blob/c70e741b19106c9e4910a52525dc00bef7933e9f/CONTRIBUTING.md) · [Formal statement and copyright notice](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/39.lean)

## Jordan's proof and the adaptation

**Jordan** is the credited author of the fixed-budget Green 39 disproof certified September 23, 2026. The submitted and readable proofs in this archive adapt its rich and sparse probability arguments to arbitrary fixed integer budgets, recalibrate the margin and power estimates, and incorporate the real-budget bridge. The submission retains its original attribution header. The original download is available from the certificate. [Jordan's certificate](https://conjectures.io/results/4c981fff-af7e-4fc8-bb2e-9fe13fd7f632) · [Original source](https://conjectures.io/results/4c981fff-af7e-4fc8-bb2e-9fe13fd7f632/solution/download)

The original 1,170,303-byte download (SHA-256 `5c730247190b1fdc7104b4302dc2eebfdd73ce63f51fdec1e4e9cc1d9a46bdfc`) contains no copyright, SPDX or license header. Conjectures.io's September submission terms describe public access to approved proofs. We found no express license in the download or those terms for third parties to redistribute or relicense Jordan's code. Permission for that underlying material remains unconfirmed. The Apache notice above records the terms of the LeftToSolve contribution and this archive's own work. [September submission terms, “Attribution and publication”](https://github.com/conjectures-io/conjectures-validator/blob/adbb1b0e8f08b900585d610ee97fd7ba06e47faa/docs/SUBMISSION_TERMS.md#attribution-and-publication)

## Integer-budget bridge

**@alecsphys** contributed the five declarations through `G39Theta.bridge` in LeftToSolve note **#514760**. The two single-file proofs and the standalone bridge preserve the credit and the `-- uses note #514760` marker. [Original note](https://lefttosolve.com/api/desk/board?problem=Green39.green_39.variant_theta&since=514759) · [Standalone bridge](readable/Green39BudgetBridge.lean)
