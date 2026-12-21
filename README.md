# Schesler’s problem

Yi Taifeng · Lean 4.37.1 · Mathlib v4.37.1 · Apache-2.0

This working revision adds the dyadic action, finite stabilizer decompositions, the geometric Sigma calculation under explicit hypotheses, and unconditional independent cohomology classes on the character kernels. The previous comparison targets and verification record cover the original 25 statements only. A new comparison is in preparation.

The theorem `Schesler.schesler_three` is conditional on `DyadicAction.BrownInput`, `GraphWreathInput`, `DiscreteInput` and `CentralActionInput`. Theorem `Schesler.Bar.all_degrees` requires none of those hypotheses.

## AI disclosure

GPT-6.3 Astra had access to Wolfram Alpha and Visual Studio Code and provided substantial assistance with developing the proof, writing the manuscript and preparing the Lean formalization. The author takes full responsibility for the contents of this work.
