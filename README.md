# Schesler’s problem

Yi Taifeng · Lean 4.37.1 · Mathlib v4.37.1 · Apache-2.0

This working revision adds the dyadic action, finite stabilizer decompositions, the geometric Sigma calculation under explicit hypotheses, and unconditional independent cohomology classes on the character kernels. It also proves torsion-freeness, obstructions to finite resolutions of the kernels and nonnegative monoids, and nonmembership in homological Sigma. The Lean kernel and con-ron checked 64 declarations. The metadata and detailed verification record are being updated from the original 25 targets.

The theorem `Schesler.schesler_three` is conditional on `DyadicAction.BrownInput`, `GraphWreathInput`, `DiscreteInput` and `CentralActionInput`. Theorem `Schesler.Bar.all_degrees` requires none of those hypotheses.

## AI disclosure

GPT-6.3 Astra had access to Wolfram Alpha and Visual Studio Code and provided substantial assistance with developing the proof, writing the manuscript and preparing the Lean formalization. The author takes full responsibility for the contents of this work.
