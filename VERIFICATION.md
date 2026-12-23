# Local verification

The installed Lean 4.36.0 toolchain compiled the Challenge and Solution in a fresh directory using the pinned mathlib cache. The export list includes both named theorems, quotient primitives, legal axioms and Lake's primitive targets. Local Lake Comparator accepted the exports, including its paranoid pass. The separate con-ron run also accepted the solution in verified mode.

This is local evidence only. Windows lacks Linux namespace isolation. Lake ran on prebuilt local exports with sandboxing disabled, so the verifier does not independently bind the source tree to those exports. The upstream warning is preserved below. A registry build and verification remain separate.

## SHA-256

    e41f4411c3fd5808f8b66bcae797a28b88e870519455bbd01f953ebc3b19bf31  Challenge.lean
    a808f9fa13db6077b002b322577dbe8899a0317e1bce17a51e80ebfa1edddace  Solution.lean
    67dfb191d217dcf61b3f2464a68162fadc8eae6e3eae903843bac7e716847c1f  comparator.json
    693dbd37a0ab950b5dc4cb80d03ca996908270b9524c49e383667153e9f7664e  challenge.ndjson
    6bae3c44d6827b798a8981d5327b9289ca8f35d831dccffa60a82db1a3323628  solution.ndjson

## Local transcript

```text
WARNING: Sandbox disabled, this run is not trustworthy.
Running Lean paranoid kernel on solution
Lean paranoid kernel accepts the solution
Running lean4lean kernel on solution
checked 8416 declarations
lean4lean kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running con-leche kernel on solution
con-leche: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-leche: 2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul._f, Nat.mul
con-leche: accepted 8415 declarations (--verified)
con-leche kernel accepts the solution
Running con-ron kernel on solution
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: 2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul._f, Nat.mul
con-ron: accepted 8415 declarations (--verified)
con-ron kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: 2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul._f, Nat.mul
con-ron: accepted 8415 declarations (--verified)
```
