# Local verification

The installed Lean 4.36.0 toolchain compiled the Challenge and Solution in a fresh directory using the pinned mathlib cache. The export list includes all five named theorems, quotient primitives, legal axioms and Lake's primitive targets. Local Lake Comparator accepted the exports, including its paranoid pass. The separate con-ron run also accepted the solution in verified mode.

This is local evidence only. Windows lacks Linux namespace isolation. Lake ran on prebuilt local exports with sandboxing disabled, so the verifier does not independently bind the source tree to those exports. The upstream warning is preserved below. A registry build and verification remain separate.

## SHA-256

    21386f22916ceb54ecbebce6235d1fb47d8816bf728531d699c9ff054176d75d  Challenge.lean
    e0b00c78f7d830109e16253138fd7c1b976d8f0c6bf14cafc2cc0e0345d86855  Solution.lean
    8b488d4f7d035f6eb6c31e0c154387f590902cfa2fcb84802e6ed6faad5c36b1  comparator.json
    7af342cf5786e5328b90288cf91bda91f6b1d92ec012a40de8c1c85b53d7c2ef  challenge.ndjson
    0d150e0a5fa88faa02c7ac4293f06d99f8f1001c54e9e1e6d10dd63dc8aca00c  solution.ndjson

## Axiom audit

~~~text
'Separation.exactSeparation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Separation.liftedPartition' depends on axioms: [propext, Classical.choice, Quot.sound]
'Separation.rationalBand' depends on axioms: [propext, Classical.choice, Quot.sound]
'Separation.primalBridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Separation.primalPartition' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS local Lean statement replay. This does not run Comparator.
~~~

## Default

~~~text
WARNING: Sandbox disabled, this run is not trustworthy.
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
~~~

## Paranoid

~~~text
WARNING: Sandbox disabled, this run is not trustworthy.
Running Lean paranoid kernel on solution
Lean paranoid kernel accepts the solution
Running lean4lean kernel on solution
checked 8559 declarations
lean4lean kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running con-leche kernel on solution
con-leche: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-leche: 2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul._f, Nat.mul
con-leche: accepted 8558 declarations (--verified)
con-leche kernel accepts the solution
Running con-ron kernel on solution
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: 2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul._f, Nat.mul
con-ron: accepted 8558 declarations (--verified)
con-ron kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
~~~
