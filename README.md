# Continuous quadratic separation and equal partition

Patrick S J Loughran · MIT · Lean 4.36.0

This project isolates two mathematical steps of Theorem 4 of [Two-Stage Online Quadratic Allocation with Recourse](https://doi.org/10.5281/zenodo.25558782) (Zenodo preprint v1.0.0, 23 December 2026). Solution.lean adapts the companion Hardness.lean to Lean's module system. Both were developed with the manuscript. This is the same proof in a registry layout.

## Why this result matters

A continuous stress test appears to allow the adversary to divide mass freely. Here a strictly positive gap can be witnessed by a discrete support choice even though the original variables are real. This isolates the step connecting continuous recourse to subset selection for researchers in mathematical optimization and online algorithms. The [companion research project](https://github.com/PhatDot1/quadratic-allocation-recourse) contains the original Lean development in lean/Hardness.lean. This repository includes the entire proof needed for the two declarations.

## Statements

Use finite masses a summing to one and write E for their weighted mean. Fix 1.122 ≤ R ≤ 1.123. Define

    g(f) = 7/25 − R/(4−f) + f/(100R−99−f).
    P(t,d) = 7/25 + E[d]/5 + 0.99 E[d²] + E[d]²/100
             − R ((1−E[t]+E[d])²/3 + E[t²]).

1. **Separation.exactSeparation** allows zero masses. There exist vectors with 0 ≤ d ≤ min(t,1), E[t−d] ≤ 1 and P(t,d) > 0 exactly when some subset has mass f with g(f) > 0. A continuous adversary therefore induces a discrete support decision. Both implications use strict positivity.
2. **Separation.liftedPartition** starts with positive integers of total B > 0. Set c = (0.306−0.27R)/0.0144 and h = (1.12−R)(R−0.99)+0.0072c². Assume 0 < h < 0.0072/(20B)². Scale the items by 1/(10B) and add masses c−0.05 and 0.95−c. All masses are positive and at most one. For x ≥ 0 with aᵢxᵢ ≤ 1 let d = min(x,1), require d ≤ t and E[t−d] ≤ 1. Fix r = 0.1+(E[d]−d)/100 and V = t−d. Add to P the mean change in (r+z)²−R(V+z)² when z changes from d to x. The resulting trial is positive for some feasible t,x exactly when some items sum to B/2.

Completing the square after clearing the positive denominators confines a positive subset to within 1/(20B) of c. The first extra mass then forces the selected item total to equal B/2. The trial uses a particular response outside the clipped box. The paper separately relates it to optimal cost and constructs a rational R. Neither polynomial bit complexity nor NP-completeness is a Lean declaration.

## Reproduction

Use an existing Lean 4.36.0 installation and the compiled dependencies pinned in lake-manifest.json. Run `python -B check_local.py` from the root with LEAN_PATH pointing to all compiled dependency libraries. LEAN can specify the executable. With a populated Lake workspace use `lake env python -B check_local.py`.

Challenge.lean intentionally contains two open statements. Solution.lean contains no holes. The local script checks the solutions against the challenge types by proof application and audits dependencies. Allowed axioms are propext, Classical.choice and Quot.sound. This test is distinct from running Comparator or a second kernel. The submission configuration selects both results. No registry acceptance is claimed.

For a sandboxed verification on a compatible Linux system with bubblewrap and Lean 4.36.0, run `lake comparator --config=comparator.json --paranoid` from the project root. [Local audit](VERIFICATION.md) describes the separate Windows export checks and their limits.
