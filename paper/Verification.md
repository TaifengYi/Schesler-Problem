# Checking the journal manuscript

[The paper](Schesler.pdf) and [LaTeX source](Schesler.tex) use the Lean files at [1142dc4119c048f5a8f48155440ebca2e70546c8](https://github.com/TaifengYi/Schesler-Problem/commit/1142dc4119c048f5a8f48155440ebca2e70546c8). A full archive contains the sources and logs, so no repository access is needed to inspect it. Run the [reproduction commands](../VERIFICATION.md) from the repository root. To typeset the paper, run pdfLaTeX twice in this directory with the AMS, Latin Modern, TikZ, microtype, needspace, hyperref, bookmark, array and booktabs packages installed.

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

## What the audit establishes

The definitions used in the two target statements can be read in [Challenge.lean](../Challenge.lean). In particular, `TypeF` uses a classifying space with a finite skeleton, `InSigma` uses continuous height and controlled fillings, and `Resolution.HomSigma` uses the nonnegative monoid. The statement module is separate from the solution. Its two placeholders specify what Comparator is to check. They are excluded from the proof dependencies, as is the historical statement module.

No cited paper is imported as an axiom. [CheckedInputs.lean](../CheckedInputs.lean) proves `brown_input` and `cw_action_criterion`. [RipsComparison.lean](../RipsComparison.lean) proves `comparison_input`. [Geometry.lean](../Geometry.lean) assembles the results and proves the unconditional statements. The word `input` records how a theorem is used in a later argument.

From the project root, `lake env lean GeometryAudit.lean` prints the following lines among its results, recorded in [GeometryAudit.txt](../checks/GeometryAudit.txt).

```text
'Schesler.brown_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.comparison_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.extension_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'Schesler.Circle.full_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are propositional extensionality, classical choice and soundness of the quotient construction. The [replay](ReplayPaper.lean) imports external dependencies, checks the local declarations for axioms and proof holes, then replays their proof terms. The [comparison](../checks/PrimaryComparison.txt) checks the solution against separately exported formal statements. A mathematical reader must still check the interpretation of the definitions, the correspondence with the cited questions and the proofs in the article.

## How the shorter arguments enter the proof

The names below omit `Schesler.`. [ProofRoutes.lean](../ProofRoutes.lean) checks dependencies by following the values of constants in the project, including private proof terms. For the two main results it requires 22 and 25 named steps respectively. It also checks six companion declarations. The [output](../checks/ProofRoutes.txt) records the result. The check distinguishes keeping an earlier lemma in an imported module from using its proof. The correspondence between mathematical definitions and prose remains a question for the reader.

### Proposition 3

[FiniteCube.lean](../FiniteCube.lean) constructs the inclusion and retraction for a finite induced graph. Both preserve the face order, even when a direction is collapsed. The composite fixes an entire compact image once a finite set of letters for all its corners has been chosen. `Short.Cubes.from_finite_graphs` therefore reduces the filling problem to `Short.finite_cube_fills`. The finite case uses the descending links in finite word balls, with [WallLength.lean](../WallLength.lean) proving the facts about decreasing directions and [CubeFill.lean](../CubeFill.lean) handling deletion of a longest vertex. The conclusion is the precise skeleton connectivity used in the article. The full Salvetti theorem is cited for context.

[FlagCentre.lean](../FlagCentre.lean) identifies the kernel of the permutation action on the corners of a flag's largest cube. It is a conjugate of the pointwise clique stabiliser. The proof of `Short.normal_coset_product` uses its normality directly. The conjugates commute in the centre of the kernel, and their product has character value equal to the original value times the index. The geometry in [SigmaAction.lean](../SigmaAction.lean) supplies controlled fillings. The two entry points in [Geometry.lean](../Geometry.lean) are `graph_wreath` and `flag_action`.

### Lemma 4 and Corollary 5

In [TupleComparison.lean](../TupleComparison.lean), `G` denotes the monoid $M$ and `K` the group $A$ of the article. A list of length $s+1$ represents a tuple in degree $s$. The empty list gives the augmentation. `TupleComparison.comparison_maps` constructs the comparison through the requested finite degree, carrying the maps on cycles and the preceding homotopy along the partial free resolution.

* To define $f$ on a free generator, cone the previously mapped boundary to the identity, then extend by $M$-linearity.
* For $g$, normalise the first entry of a tuple using its Artin component. Lift on the representatives and extend by $A$-linearity.
* For $H_s$, cone the error on a tuple to its first entry. The field `Comparison.identity` asserts $\partial H_s=1-f_sg_s-H_{s-1}\partial$ on chains in degree $s$.

Only $f$ has to respect the entire monoid. The finite supports of the basis images and uniform vanishing on their translates imply $y_\Omega f_s=0$. The cocycle condition removes the other boundary term. `TupleComparison.eventually_exact` returns the primitive $y_\Omega H_{s-1}$. [GraphNecessary.lean](../GraphNecessary.lean) applies this result in `eventually_box` and tests the primitive against the commuting cube. The two uses are the group orbit test and the obstruction for a nonnegative monoid.

### Lemma 6

`Circle.T` acts on the line. Its image on the circle is `Circle.Thompson.Base` in [CircleQuotient.lean](../CircleQuotient.lean). The file proves that the kernel consists of integer translations, identifies it with the integers and proves its centrality. Fixing the lift of a marked point removes precisely this ambiguity, leaving a product of interval groups. [CircleActionF.lean](../CircleActionF.lean) uses the subdivision of the skeleton of the full simplex on the circle points to deduce finiteness from tuple orbits and the nonempty marked stabilisers. [ShortExtension.lean](../ShortExtension.lean) pulls a free quotient action back to the extension and identifies the cell stabilisers with the kernel. [CircleLiftShort.lean](../CircleLiftShort.lean) combines these results in `Circle.Thompson.lift_via_extension`.

### Section 9, Theorem 1 and Corollary 2

[SolutionCore.lean](../SolutionCore.lean) proves `raag_torsion_free` by moving one generator into a free group indexed by the original Artin group. [LiftEndpoints.lean](../LiftEndpoints.lean) checks the three rows of the endpoint table, using affine interpolation on every interval and periodicity to keep track of full turns. `Circle.Endpoints.two_turns` gives the common iteration argument. [CharacterShort.lean](../CharacterShort.lean) uses vanishing on the lift group in the proof that every character factors uniquely.

[ShortObstruction.lean](../ShortObstruction.lean) applies the clique obstruction to the index-four subgroup and to the nonnegative monoid separately. [Geometry.lean](../Geometry.lean) combines these exclusions with the positive halves of the two formulas. `Circle.same_group_short` then uses the direction $(n,1)$, the preimage of the intersection on the real chart and the index-$(n+2)$ subgroups. `Circle.strict_descent` states the full strict inclusions for both invariants.

## Supplementary alternative proof of eventual exactness

The following induction with coefficients is retained for comparison. It describes the private `Schesler.Resolution.eventually_exact`. The proof of Lemma 4 above uses `Schesler.TupleComparison.eventually_exact`. The dependency check excludes the earlier induction from the two main conclusions and the six companion proofs it inspects.

In [GraphNecessary.lean](../GraphNecessary.lean) the monoid, the group of invariance and the coefficient module are called `G`, `K` and `M`. Write them here as $M$, $A$ and $W$ to agree with the article's use of $M=A\rtimes\Lambda$. Lean works with an arbitrary filter of indices. For Lemma 4 the indices are finite sets of ordered cliques, with eventual statements holding on every set containing a fixed finite set.

### Claim with coefficients

Let $W$ be a left $R[M]$-module, projective over $R$, with a free $R[M]$-resolution finite through degree $n$. A cochain $y(\mathbf g,w)$ is $R$-linear in $w$ and its coboundary deletes entries of the tuple $\mathbf g$. We require $y(a\mathbf g,aw)=y(\mathbf g,w)$ for $a\in A$.

Suppose the invariant $n$-cocycles $y_\Omega$ satisfy, for every fixed pair $(\mathbf g,w)$,

$$
\text{eventually in }\Omega,\qquad
 y_\Omega(h\mathbf g,hw)=0\quad\text{for every }h\in M.
$$

Then eventually each cocycle has an invariant primitive valid on all inputs. In degree zero the conclusion is that each cocycle is zero. The scalar claim in the article uses $W=R$ with the trivial action and $n=s$.

### Base case and the free cover

For $n=0$ the cocycle identity makes the value independent of the single vertex. Apply the hypothesis to $(1,w_j)$ for a finite set of $R[M]$-generators of $W$. After a common threshold the value is zero on every $hw_j$. These elements span $W$ over $R$.

For $n>0$ take the beginning of the resolution

$$
0\longrightarrow W'\longrightarrow E=R[M]^\ell
  \xrightarrow{p}W\longrightarrow0.
$$

The tail gives the finiteness hypothesis through degree $n-1$ for $W'$. Choose an $R$-linear section $\iota$ of $p$. This makes $W'$ an $R$-direct summand of $E$, hence projective over $R$.

For a basis vector $[g,j]$ of $E$ over $R$, cone the tuple at its own index $g$ by setting

$$
 b_\Omega(\mathbf g,[g,j])=y_\Omega((g,\mathbf g),p[g,j]).
$$

Extend in the second variable by linearity. Translation takes $[g,j]$ to $[ag,j]$, so the cone vertex moves with the tuple. This gives invariance under $A$. Separating the first deletion in the cocycle identity gives $\delta b_\Omega(\mathbf x,e)=y_\Omega(\mathbf x,pe)$. Thus the restriction to $W'$ is a cocycle.

### Why the induction is uniform

Write $w'=\sum r_{gj}[g,j]$ with finite support. For every $h\in M$,

$$
 b_\Omega(h\mathbf g,hw')
   =\sum r_{gj}\, y_\Omega((hg,h\mathbf g),h\,p[g,j]).
$$

Only the pairs $((g,\mathbf g),p[g,j])$ are needed, independently of $h$. A finite union of thresholds works for all the summands. This is `vanishing_next`. Applying `eventually_exact` in degree $n-1$ gives one threshold for the entire restriction. Fix an index beyond it and omit $\Omega$.

When $n=1$ the restriction vanishes, so put $v=b$. Otherwise take an invariant primitive $u$ of $b|_{W'}$. The remaining task is to extend the correction to $E$ without losing invariance.

### Moving the retraction and descending

The retraction $\theta_*(e)=e-\iota(pe)$ need only be $R$-linear. For a tuple with first vertex $g_0=(a_0,\lambda_0)$ define

$$
 \theta_{g_0}(e)=a_0\theta_*(a_0^{-1}e),\qquad
 \widetilde u(\mathbf g,e)=u(\mathbf g,\theta_{g_0}(e)).
$$

There is a first vertex even for the degree-zero cochain arising when $n=2$. Since $\theta_{ag_0}(ae)=a\theta_{g_0}(e)$, the extension is invariant. The retraction can change when the first vertex is deleted. Every retraction fixes $W'$ pointwise, so the coboundaries agree there on every face. It follows that $v=b-\delta\widetilde u$ vanishes on $W'$ and still has the same coboundary as $b$.

In both cases $\gamma(\mathbf g,w)=v(\mathbf g,\iota w)$ is independent of the lift. In particular, $\iota(aw)$ and $a\iota(w)$ differ by an element of $W'$, which gives invariance of $\gamma$. Its coboundary is $y$ since $p\iota$ is the identity. These steps are implemented by `prolong` and `descend_inv` in [SolutionCore.lean](../SolutionCore.lean) and their use in `eventually_exact`.

Finally `eventually_box` specialises the argument to the trivial module. The cube may depend on the index because the primitive works on every tuple. The ordered evaluation on that cube gives the contradiction in `clique_generators_of_typeFP`.
