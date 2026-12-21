# Checking the journal manuscript

[The paper](Schesler.pdf) and [LaTeX source](Schesler.tex) use the Lean files at [4e662f8a98ccce839cf1341702f70bb2687047d8](https://github.com/TaifengYi/Schesler-Problem/commit/4e662f8a98ccce839cf1341702f70bb2687047d8). A full archive contains the sources and logs, so no repository access is needed to inspect it. Run the [reproduction commands](../VERIFICATION.md) from the repository root. To typeset the paper, run pdfLaTeX twice in this directory with the AMS, Latin Modern, TikZ, microtype, bookmark and booktabs packages installed.

Appendix A contains the correspondence table, the shortest verification procedure and the AI disclosure. The [proof guide](../PROOF_GUIDE.md) describes the models and intermediate proofs. The [verification record](../VERIFICATION.md) documents the checks of the current and historical theorem statements.

[Paper.lean](../Paper.lean) imports Geometry. Its namespace is `Schesler.Paper`.

| Manuscript | Companion results |
| --- | --- |
| Theorem 1, including zero in the character space | `coordinates`, `coordinates_apply` |
| Equation (1) on all positive rays | `sigma_formula` |
| Equation (2) for every lattice subgroup | `below_q`, `preimage_formula` |
| Primitive kernels, including the example following Figure 2 | `primitive_kernel`, `three_arrows` |
| Corollary 2 on the same group | `three_answers` |
| Figures 2 and 3 | `triangle_check` |
| Proposition 8 for the intermediate group | `clique_formula` |

The figure check constructs the three ordered vertices with cut zero, verifies closure and the colour sum, and computes the transformation of labels from (2, −1, 4) to (0, 0, 5). The kernel statement for (2, −1) is a separate theorem. See [the ten axiom reports](CompanionAudit.txt) and [replay including the companion](CompanionReplay.txt).

## Following the two clique arguments

**Proposition 3.** The article invokes Kropholler–Martino for finiteness, the finite Salvetti complex theorem for connectivity and the Meier–Meinert–VanWyk action criterion for geometric Sigma. The formal proof builds the geometry directly. [WallLength.lean](../WallLength.lean) identifies the decreasing directions at a vertex, and [CubeFill.lean](../CubeFill.lean) fills spheres by removing longest vertices in finite subcomplexes. The two approaches meet at the flag stabilisers. In the paper the kernel of the action on the corners is normal, so one takes the product of conjugates immediately. [CentralIndex.lean](../CentralIndex.lean) handles an arbitrary finite-index subgroup by first passing to the normal core. [SigmaAction.lean](../SigmaAction.lean) supplies the controlled fillings and [CubeAssemble.lean](../CubeAssemble.lean) assembles the criteria.

**Lemma 4.** In [GraphNecessary.lean](../GraphNecessary.lean), the acting monoid, the group under which cochains are invariant and the coefficient module are called `G`, `K` and `M`. They correspond respectively to $M$, $A$ and $W$ in the proof of the claim. The formal statement works with an arbitrary filter. For the application, “eventually” means on all finite sets of cliques containing a fixed finite set.

1. `vanishing_next` carries uniform vanishing on translates to the kernel of a free cover.
2. `eventually_exact` is the induction in the claim. It gives an invariant primitive on all inputs for each sufficiently late cocycle.
3. `eventually_box` applies this to the trivial module. The cube may depend on the index of the cocycle.
4. `clique_generators_of_typeFP` uses the ordered evaluation on that cube to obtain the finite generating set.
