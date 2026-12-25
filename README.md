# Continuous quadratic separation and equal partition

Patrick S J Loughran · MIT · Lean 4.36.0

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-11-20-000003.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-20-000003)

This project formalizes the mathematical reduction of Theorem 4 of [Two-Stage Online Quadratic Allocation with Recourse](https://doi.org/10.5281/zenodo.25558782) (Zenodo preprint v1.0.0, 23 December 2026). Solution.lean adapts the companion Hardness.lean to Lean's module system. Both were developed with the manuscript. The registry proof also supplies a rational witness and quantifies over all feasible responses.

## Why this result matters

A continuous stress test appears to allow the adversary to divide mass freely. Here a strictly positive gap can be witnessed by a discrete support choice even though the original variables are real. This isolates the step connecting continuous recourse to subset selection for researchers in mathematical optimization and online algorithms. The [companion research project](https://github.com/PhatDot1/quadratic-allocation-recourse) contains the original Lean development in lean/Hardness.lean. This repository includes the entire proof needed for all five declarations.

## Statements

Use finite masses a summing to one and write E for their weighted mean. Fix 1.122 ≤ R ≤ 1.123. Define

    g(f) = 7/25 − R/(4−f) + f/(100R−99−f).
    P(t,d) = 7/25 + E[d]/5 + 0.99 E[d²] + E[d]²/100
             − R ((1−E[t]+E[d])²/3 + E[t²]).

1. **Separation.exactSeparation** allows zero masses. There exist vectors with 0 ≤ d ≤ min(t,1), E[t−d] ≤ 1 and P(t,d) > 0 exactly when some subset has mass f with g(f) > 0. A continuous adversary therefore induces a discrete support decision. Both implications use strict positivity.
2. **Separation.liftedPartition** starts with positive integers of total B > 0. Set c = (0.306−0.27R)/0.0144 and h = (1.12−R)(R−0.99)+0.0072c². Assume 0 < h < 0.0072/(20B)². Scale the items by 1/(10B) and add masses c−0.05 and 0.95−c. All masses are positive and at most one. For x ≥ 0 with aᵢxᵢ ≤ 1 let d = min(x,1), require d ≤ t and E[t−d] ≤ 1. Fix r = 0.1+(E[d]−d)/100 and V = t−d. Add to P the mean change in (r+z)²−R(V+z)² when z changes from d to x. The resulting trial is positive for some feasible t,x exactly when some items sum to B/2.

3. **Separation.rationalBand** constructs a rational bracket by repeated halving for every B > 0. Its left endpoint satisfies both strict height bounds. The existential proof uses a loose iteration bound. The paper gives the logarithmic stopping rule.
4. **Separation.primalBridge** proves that the clipped response is nonnegative, conserves late volume and gives exactly the trial gap when the offline allocation is t−d.
5. **Separation.primalPartition** gives a rational threshold and positive unit-sum masses for every positive integer instance of positive total. Equal partition is equivalent to existence of a demand and feasible offline plan whose cost times the threshold is strictly beaten in the adverse direction by **every** feasible online response.

In paper units set wᵢ = 1/aᵢ where aᵢ here is a mass. Multiply x, v and r coordinatewise by the masses for physical demand, offline late volume and online response. The cap becomes aᵢxᵢ ≤ 1. Early coefficients are 1/3 and switching coefficients 99wᵢ. Optimal early spreading gives the squared residual divided by three. This change of units is informal. The proof starts with normalized primal costs. For the reverse implication the partition supplies a capped witness. Every deviation adds 100 times the weighted mean square deviation because its linear term has zero mean. In the forward implication it suffices to test the feasible clipped response.

Completing the square after clearing the positive denominators confines a positive subset to within 1/(20B) of c. The first extra mass then forces the selected item total to equal B/2. The trial uses a particular response outside the clipped box. The final theorem removes the trial restriction. Neither polynomial bit complexity nor NP-completeness is a Lean declaration.

## Reproduction

Use an existing Lean 4.36.0 installation and the compiled dependencies pinned in lake-manifest.json. Run `python -B check_local.py` from the root with LEAN_PATH pointing to all compiled dependency libraries. LEAN can specify the executable. With a populated Lake workspace use `lake env python -B check_local.py`.

Challenge.lean intentionally contains five open statements. Solution.lean contains no holes. The local script checks the solutions against the challenge types by proof application and audits dependencies. Allowed axioms are propext, Classical.choice and Quot.sound. This test is distinct from running Comparator or a second kernel. The submission configuration selects all five results. No registry acceptance is claimed.

For a sandboxed verification on a compatible Linux system with bubblewrap and Lean 4.36.0, run `lake comparator --config=comparator.json --paranoid` from the project root. [Local audit](VERIFICATION.md) describes the separate Windows export checks and their limits.
