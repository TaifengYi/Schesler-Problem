# Strict descent of the BNSR invariants in every degree

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-23-000077.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000077) [![Zenodo DOI 10.5281/zenodo.25543562](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25543562-0077AA)](https://doi.org/10.5281/zenodo.25543562)

**Yi Taifeng** · Lean 4.37.1 · Mathlib v4.37.1 · Apache-2.0

**Verified and registered by Palomar** · [PALOMAR-2026-12-23-000077, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000077&version=1) · 23 December 2026

**Cite the preprint.** Yi Taifeng (2026). *Strict descent of the BNSR invariants in every degree*, v1. Zenodo. [doi:10.5281/zenodo.25543562](https://doi.org/10.5281/zenodo.25543562)

[Geometry.lean](Geometry.lean) proves all seven inputs of the original moving-cut reduction. The main theorem `Schesler.Circle.full_solution` has no geometric hypotheses. It gives one group and one split projection of rank two satisfying `VerifiedPart`, `AllDegrees` and `ThreeProperties` together. The general theorem `Schesler.Circle.all_degrees_unconditional` works on the explicit projection in every positive rank.

[Read the manuscript](paper/Schesler.pdf) · [Check the formal statements](Challenge.lean) · [Reproduce the checks](VERIFICATION.md)

The default [comparison](comparator.json) names the unconditional existence theorem for each positive rank and the combined answer in rank two. In the first, fix a dimension and look at an integer direction whose coordinates have no common factor. The sum of the absolute coordinates is the first degree in which that direction disappears. This determines the finiteness of every lattice subgroup preimage as well. In the second, the very same rank-two group witnesses strict descent, a non-open intersection and a sequence of proper subgroups with kernels of every finite finiteness length.

The 279-line statement file imports only Mathlib modules. Neither it nor the file of historical targets is imported by the proof. [Paper.lean](Paper.lean) gives the formulas in the notation of the paper and verifies the three-arrow example of Figures 2 and 3.

## Check the result

Palomar verified both unconditional theorems at [commit `a91a5c34`](https://github.com/TaifengYi/Schesler-Problem/tree/a91a5c340964641c33ac441ac780218446f46fb7) using [comparator.json](comparator.json). The optional [legacy comparison](legacy-comparator.json) covers the earlier reduction.

The Zenodo archive contains [commit `bcc81046`](https://github.com/TaifengYi/Schesler-Problem/tree/bcc81046d795f177f5658fa09322ace5cc4f3b07). The [next commit](https://github.com/TaifengYi/Schesler-Problem/commit/a91a5c340964641c33ac441ac780218446f46fb7) adjusted a proof in `intAt` for Lake Comparator. Both theorem statements and the manuscript are unchanged.

From the project root, with the pinned Lean toolchain and dependencies available, run

```sh
lake exe cache get
lake build
lake env lean GeometryAudit.lean
lake env lean Replay.lean
lake env lean -o .lake/build/lib/lean/Paper.olean Paper.lean
lake env lean paper/ReplayPaper.lean
lake env lean ProofRoutes.lean
```

The default build compiles the proof. A minimal client file can read

```lean
import Geometry

#check Schesler.seven_inputs
#check Schesler.Circle.all_degrees_unconditional
#check Schesler.Circle.full_solution
#print axioms Schesler.Circle.full_solution
```

[VERIFICATION.md](VERIFICATION.md) records the checks, including a separate comparison with the original statements. [PROOF_GUIDE.md](PROOF_GUIDE.md) explains how the proof fits together and where to inspect each step.

## What the group satisfies

For every $d>0$, the finitely generated torsion-free group $G=\mathrm{Circle.G}\ d$ has a split quotient $p:G\to\mathbb Z^d$. Every real character factors uniquely through $p$. Its positive-ray space is homeomorphic to the unit sphere for the maximum norm. An involutive automorphism induces the antipodal map.

Let $q(v)=\sum_i|v_i|$ for a primitive integral vector $v$. For each $m\ge0$ and each nonzero commutative coefficient ring $R$ with identity, the verified formulas give the following conclusions.

- The group has type $F_m$. The kernel of the integral character associated to $v$ has type $F_m$ precisely when $m<q(v)$.
- The preimage of an additive subgroup $D\le\mathbb Z^d$ has type $F_m$ if and only if it has type $FP_m(R)$. The test is that no nonzero integral covector of weight at most $m$ annihilates $D$.
- Geometric and homological Sigma agree in degree $m$ on the entire nonzero real character space. The excluded directions are exactly the positive rays of primitive integral covectors of weight at most $m$.

For $d\ge2$ both sequences descend strictly in every degree. A separating direction is $(m,1,0,\ldots,0)$. The rays missed in some degree form a countable dense set with dense complement. They have measure zero for every measure on the ray space vanishing on singletons, with the measurable-space and measure instances in `missed_null`.

In rank two the intersection fails to be relatively open. For each $n\ge0$ the same group has a proper subgroup of index $n+2$ mapping onto the integers with kernel of type $F_n$ and failing $F_{n+1}$. The subgroups are pairwise distinct.

## The seven original inputs

All names in this table have prefix `Schesler.`. The original construction and reduction are divided between [SolutionCore.lean](SolutionCore.lean) and [Solution.lean](Solution.lean).

| Required statement | Proof | Entry module |
| --- | --- | --- |
| `DyadicAction.BrownInput` | `brown_input` | CheckedInputs |
| `AllF Circle.T` | `Circle.Thompson.lift_via_extension` | CircleLiftShort |
| `GraphWreathInput` | `graph_wreath` | Geometry |
| `CentralActionInput` | `flag_action` | Geometry |
| `Circle.FIndexInput` | `f_index` | FIndex |
| `Circle.SigmaIndexInput` | `sigma_index` | SigmaIndex |
| `Circle.ComparisonInput` | `comparison_input` | RipsComparison |

[ProofRoutes.lean](ProofRoutes.lean) checks that the final proof terms use the finite-graph reduction, the product over the corner kernel, both chain comparisons, the extension argument and the lifted endpoint tables. The [manuscript guide](paper/Verification.md) explains the individual steps.

The rank-two result on the explicit group is `Circle.rank_two_solution`. Other direct corollaries are `Circle.strict_descent`, `Circle.missed_countable`, `Circle.missed_null` and `Circle.both_dense`. The original `Circle.full_reduction` is still available for users who want the implication with its seven named premises.


## Why the extra character disappears

The earlier fixed-cut group `Ambient` admits a character summing Artin exponents. In the extension the second screw motion conjugates every Artin letter to its inverse. A real character is invariant under conjugation, so its value on each letter is zero. The first screw motion reflects the cut, interchanges the endpoints and negates the lamps. Transitivity makes all single-site values equal, so these vanish too. The Hantzsche–Wendt group is modeled by integral triples in half-unit coordinates. Its translation lattice has index four and it has no nonzero real character.

The dyadic lift group acts on dyadic rationals, with period-one equivariance and a finite piecewise linear description on each unit interval. The proof uses explicit identities in place of a simplicity theorem. Write $t_a$ for translation by $a$, $f$ for the periodized interval rotation and $f_R$ for its periodized right-half copy. Lean checks

$$
(t_{1/2}f)^3=t_2,\qquad (t_{1/4}f)^5=t_2,\qquad (t_{5/8}f_R)^3=t_2.
$$

Applying a character to the first two identities forces its value at $t_1$ to vanish. Dyadic divisibility then kills all translations. The third identity and generation of the interval group finish `Circle.Endpoints.no_lift_character`. The proof of `Circle.Short.full_character` uses this vanishing directly.

To transfer the obstruction, `includeExpanded_transversal` supplies four representatives of height zero. Restricting a finite free module along this inclusion gives a finite free module with four times the original rank. This applies both to kernels and to the nonnegative character monoids. It transports the direct cochain obstructions without a change of coefficients.

For the moving cut, [TupleComparison.lean](TupleComparison.lean) constructs the comparison maps of Lemma 4. A cocycle vanishing on all monoid translates of finitely many tests pulls back to zero on the finite free module. Composing with the homotopy gives an Artin-invariant primitive. The commuting-cube test in [GraphNecessary.lean](GraphNecessary.lean) contradicts the existence of this primitive whenever the required orbit condition fails.

## Earlier fixed-cut model

From here through the discussion of the earlier model, $G_d$ is local notation for the fixed-cut example. The manuscript reserves $G_d$ for the moving-cut extension. Its obstruction proofs are also used in the circle construction. The theorem `extra_character` concerns this earlier model alone.

Fix the ordered dyadic action defined below. The group $G_d$ constructed in the proof is torsion-free and finitely generated for $d>0$. It carries a family of integral characters indexed by vectors $v$ in $\mathbb Z^d$. For each primitive $v$, the character is onto. Write $q=\|v\|_1$ and $K_v$ for its kernel. Lean proves the following without any assumed geometric finiteness criterion.

- $K_v$ is finitely generated exactly when $q>1$.
- Over **every nonzero commutative ring with identity** $R$, there are infinitely many independent classes in $H^q(K_v;R)$ with trivial coefficients. In particular, $K_v$ fails $FP_q(R)$.
- Every positive real multiple of the character fails the homological $\Sigma^m(G_d;R)$ test for every $m\ge q$. In degree one this exclusion is exact on the subspace of translation characters.
- For $d=2$ and $v=(n,1)$, the same group realizes these obstructions for all $n\ge0$. The cohomology and kernel $FP_{n+1}$ obstructions persist on the kernels of epimorphisms of pairwise distinct proper subgroups of indices $n+2$.
- In this group $\Sigma^0(G_2;R)\supsetneq\Sigma^1(G_2;R)\supsetneq\Sigma^2(G_2;R)$, witnessed by $(0,1)$ and $(1,1)$. The two kernels have exact homological finiteness lengths zero and one. The proof establishes the inclusions themselves by truncating resolutions.

The separate theorem `Schesler.fixed_cut_solution` proves `ThreeProperties (Ambient DyadicAction.action 2)`. The fixed-cut proof combines the geometric inclusion with direct homological exclusions on the translation subspace. The original lemma `schesler_three` uses a general two-sign discrete kernel criterion. That separate general criterion, `DiscreteInput`, remains unproved here. Neither unconditional construction uses it.

## Construction

Let a group act by order automorphisms on an infinite linearly ordered set X. Use one fixed linear order throughout. An arrow has a tail, a head, a distinguished coordinate j, a signed coordinate colour and an integer label. Its colour cannot be negative in coordinate j. Any arrow that fails to ascend must have colour +j. Two arrows are adjacent when they share j, have distinct tails and distinct heads, and at least one ascends. Loops are allowed as arrows. The graph whose vertices are these arrows is simple.

The acting group is

$$
H=(\mathbb Z^{(X)}\rtimes U)\times\mathbb Z^d.
$$

An actor transports the endpoints by its order automorphism. It then adds to the label the difference of a finitely supported function at the transported endpoints and the signed coordinate of its translation. The ambient group is the semidirect product of the right-angled Artin group on this graph by H. Lean builds the Artin group from its presentation and proves that the action respects the relators.

For a subgroup $D\leq\mathbb Z^d$, restrict actors to translations in D. Suppose that the order action has finitely many orbits on tuples of each finite length. For $d>0$, the following are equivalent.

1. For every $s\leq m$, there are finitely many orbits of ordered s-cliques.
2. Every nonzero $v\in\mathbb Z^d$ with $\|v\|_1\leq m$ pairs nontrivially with some element of D.

In particular, if $D=\ker v$ for primitive v, the criterion is exactly $m<\|v\|_1$. The character with coordinates $(n,1)$ maps the whole ambient group onto the integers and the criterion holds exactly through degree n.

For a nonzero real covector w, a second test asks whether its evaluation on the translation component is nonzero somewhere on **each** pointwise clique stabilizer through size m. It fails exactly on positive rays through primitive integral vectors of one-norm at most m. In the chart represented by $(x,1)$, the allowed set at degree m is

$$
C_m=\mathbb R\setminus
\{a/b\mid a,b\in\mathbb Z,\ b\ne0,\ |a|+|b|\le m\}.
$$

For example, degree 1 excludes 0, and degree 2 also excludes 1 and −1. In every degree $m\ge0$, the slope m belongs to $C_m$ and drops out of $C_{m+1}$. The intersection is the set of irrational numbers. Lean proves that it is dense, has empty interior and is not open in the real line. These sets are defined by stabilizers. The theorem `fixed_cut_formula` applied to `comparison_input` gives both equivalences on translation characters in every degree.

## Why the thresholds occur

A set of arrows is balanced if its tails and heads give the same set. The difference equations for a gauge have a solution precisely when the right-hand sides sum to zero on every balanced subset. The proof removes a leaf when the endpoints are unbalanced. In the balanced case it removes an equation, solves the smaller system and recovers the last equation by summation.

A clique has at most one nonascending arrow. Every directed cycle must use it. A nonempty balanced subset therefore has nonzero colour sum, with positive distinguished coordinate and one-norm at most its size. The label sum around it is unchanged by gauges. Translations change that sum by pairing with the colour sum. A nonzero image in the integers leaves only finitely many residue classes. The proof encodes these residues together with the endpoint configuration and colours.

Conversely, a short nonzero integral vector, after a possible sign change, can be written as a sequence of signed coordinate steps with a positive distinguished step last. A cyclic ordering of this many endpoints realizes the steps as a clique. If the vector annihilates D, varying one label gives infinitely many orbits. This explains why the first obstruction occurs at the one-norm.

For the real calculation, Lean determines the projected stabilizer and solves the separation problem on the integral lattice. It normalizes integral covectors using a generator of the image of the pairing. Allowing either sign converts the union of real lines to the stated union of positive primitive rays.

## From cliques to obstructions

The dyadic group consists of increasing permutations of the dyadic rationals which fix the complement of the open unit interval and are piecewise affine with finitely many breakpoints and slopes powers of two. The proof interpolates any finite order pattern. It splits a pointwise stabilizer at its marked points, identifying it with one copy of the group per gap. For finite generation it subdivides the interval into equal dyadic intervals whose images are aligned dyadic intervals. A rotation and its right-half rescaling normalize either partition to the same partition. Comparing the two normalizations gives a word for the original element.

For torsion-freeness, first consider an Artin element represented on finitely many vertices. Retracting away from one vertex reduces the support. Its contribution before retraction can be recorded in a free group on conjugates. The semidirect product calculation and torsion-freeness of free groups give the induction. Order preservation gives torsion-freeness of the dyadic factor.

The cohomology calculation uses homogeneous cochains on lists of vertices. The differential alternately deletes one entry. Exponent sums on the Artin group give a crossed homomorphism. The cup cochain evaluates the successive exponent differences against an indicator of an ordered orbit. Each commuting test tuple gives an iterated prism. On a coboundary its evaluation is zero. On the selected cup cochains it is the Kronecker delta, because only one ordering survives. This works also in positive characteristic.

`Resolution.Free G R k` is the direct sum of copies of $R$ indexed by $G\times\{1,\ldots,k\}$ with left translation. This is the free monoid-ring module of rank $k$. The recursive definition of `TypeFP` asks for finite free covers of the successive kernels through the specified degree. It uses the finite free formulation of $FP_m$.

In the earlier fixed-cut proof, to obstruct a resolution, contract a cocycle on a free cover by inserting the group coordinate of a basis element. Restrict to the kernel. If a combination there were a coboundary, extend its primitive using a linear retraction conjugated by the first vertex. Subtracting that boundary allows descent to the original module. Thus independence survives the degree shift. In degree zero, evaluation on finitely many generators contradicts the strong rank condition.

For a nonnegative monoid, the proof uses an additional support condition. Move a test clique to character values tending to minus infinity. Every positive translate of a fixed tuple eventually misses its support. This uniform vanishing survives each degree shift. At degree zero a single nonzero class would then vanish on all translates of a finite set of generators. This proves nonmembership directly, without a geometric comparison theorem.

For the degree-one converse, the proof uses connectivity of a right Cayley graph after forgetting edge directions. Positive powers of a central actor raise walks above height zero. A nonzero stabilizer value lets the proof choose positive transport to every required vertex.

For an arbitrary epimorphism to the integers, the degree-one discrete criterion is proved separately. Choose an element mapping to one. In each half-monoid, projecting a walk to its horizontal component expresses the kernel using translates of a finite set by powers of this element. The two signs give opposite bounds. A finite band of conjugates then generates the kernel. The converse uses a generating set for the kernel together with a lift of the positive generator. This argument concerns $FP_1$ and the monoid definition of homological Sigma.

## Geometric inputs for the earlier model

The definition `TypeF G m` uses a connected Hausdorff CW complex with fundamental group isomorphic to G, a surjective covering map from a contractible space, and finitely many cells in every dimension through m. The definition `AllF G` means that this holds for every m. Its witnesses may vary with m. This distinction matters when comparing it with a formulation using one classifying space.

`InSigma` uses nonzero additive real characters. In positive degree it asks for a nonempty, free, proper cellular model of dimension at most $m$ with finitely many cell orbits, connectivity through $m-1$, and a continuous equivariant height. Maps of spheres of dimensions below $m$ in a superlevel must become nullhomotopic in a uniformly lower superlevel. The proof checks the scaling and isomorphism rules for this formulation. `LimitOpen` tests relative openness in the pointwise topology of nonzero characters.

The proof uses the complete graph on the complement of a marked finite set to identify the corresponding Artin group with the integer lamps there. It deduces the required marked subgroup statement from the ordered action and graph-wreath criterion. For a tuple of arrows, the endpoint values and translation coordinates give a homomorphism on its stabilizer. The kernel is the marked group. Each image element has a central lift supported on the marked endpoints together with its translation. Splitting off cyclic images one coordinate at a time yields the finiteness claim, using the one-vertex graph for products with the integers. This part requires no additional extension-closure assumption.

The restriction to an acting subgroup K is handled by an explicit isomorphism between the Artin product for the restricted action and the preimage of K. Applying this to the lattice subgroups gives the finiteness threshold. Finally, for an epimorphism $\chi:G\to\mathbb Z$, the subgroup $\chi^{-1}((n+2)\mathbb Z)$ has index $n+2$. Dividing the restricted character by $n+2$ preserves the kernel up to isomorphism.

The exponent-sum character in the fixed-cut construction is nonzero on an Artin generator where every translation character vanishes. The involution in the moving-cut group rules this out. The two constructions have different character spaces.

## Original comparison targets

All names below have prefix `Schesler.`. The moving-cut rows use the namespace `Schesler.Circle`. See [LegacyChallenge.lean](LegacyChallenge.lean) for these earlier statements and the two Solution modules for their proofs. They remain available as a separate regression test.

| Declaration | Meaning |
| --- | --- |
| `gauge_criterion` | Solvability of the finite incidence equations with injective tail and head maps is equivalent to balanced sums vanishing. |
| `stabilizer_projection` | A translation can be compensated by a gauge exactly when every balanced colour sum annihilates it. |
| `orbit_threshold` | For infinite X and the tuple transport hypothesis, the finite coding condition for labelled patterns is equivalent to the short-vector criterion for D. |
| `primitive_threshold` | For the perpendicular lattice of a primitive v the pattern threshold is its one-norm. |
| `concrete_all_levels` | All order automorphisms of the rationals realize the pattern threshold $m\le n$ for $(n,1)$. |
| `visible_iff`, `visible_forever` | For infinite X, a nonzero real covector passes the pattern stabilizer test through m exactly off the short integral lines, and in every degree exactly off all nonzero integral lines. |
| `graph_threshold` | The equivalent orbit criterion holds for the actual graph action in every positive dimension. |
| `epimorphism_and_orbits` | For an infinite ordered action with finite tuple orbits, the characters $(n,1)$ are onto and the restricted clique-orbit test holds exactly for $m\le n$. |
| `rational_action` | A single group of order automorphisms of the rationals realizes this whole spectrum of orbit tests. |
| `stabilizer_rays` | For any order action on infinite X and $d>0$, the actual pointwise stabilizer test excludes exactly the specified primitive rays. |
| `chart_formula`, `chart_strict`, `chart_limit` | The formula for $C_m$, strict decrease and the dense irrational intersection with empty interior and failure of openness hold for the stabilizer test. |
| `finite_cover` | The index and kernel calculation works for any epimorphism onto the integers. |
| `proper_of_single` | The single-group conclusion implies the distinct proper finite-index conclusion. |
| `kernel_threshold`, `ambient_all` | Assuming marked subgroup finiteness, finite tuple orbits, infinite X, $d>0$ and `ArtinCriterion`, the kernel of a primitive character has the stated type threshold and the ambient group satisfies `AllF`. |
| `reduction`, `proper_reduction` | `OrderedSeed` and `ArtinCriterion` imply the single-group and proper-subgroup conclusions respectively. These are intermediate premises derived below. |
| `marked_all` | For an ordered action with finite tuple orbits and `AllF` finite point stabilizers, `ArtinCriterion` gives `AllF` for the marked lamp group. |
| `restricted_criterion` | `GraphWreathInput` applies to the preimage of any acting subgroup whose finite tuple stabilizers satisfy `AllF`. |
| `artin_criterion` | Specializing the restriction to character kernels gives `ArtinCriterion` from `GraphWreathInput`. |
| `lattice_threshold` | For infinite X, positive dimension, finite tuple orbits, `AllF` finite point stabilizers and `GraphWreathInput`, the preimage of the actors over any D has type $F_m$ exactly under the short-vector criterion. |
| `schesler_reduction` | The abstract ordered seed and graph-wreath inputs imply both group-existence statements. |
| `segment`, `interpolate`, `oligo`, `infinite_points` | Dyadic interval transport, finite pattern transport, finitely many tuple orbits and infinitely many points. |
| `stabilizer_exists`, `pointwise_all`, `order_input` | The gap decomposition is unconditional. The finiteness deductions use Brown’s input. |
| `concrete_orbits`, `concrete_reduction` | The explicit action realizes all orbit thresholds. The geometric kernel conclusions use the first two inputs. |
| `sigma_precomp`, `sigma_scale` | Isomorphisms and positive scaling preserve geometric Sigma membership. |
| `central_witnesses`, `real_lift_character`, `continuous_sigmaPath` | Central representatives, the nonzero character law and continuity of the slope path. |
| `proper_in_ambient` | Under the stated finiteness hypotheses the finite-index witnesses lie in the specified ambient group. |
| `sigma_nonvanishing`, `sigma_formula` | The original geometric implication and excluded rays on translation characters. |
| `sigma_chart`, `sigma_chart_limit` | Conditional membership on the line and its irrational limit. |
| `three_properties`, `schesler_three` | The three geometric conclusions in one group, first abstractly and then in the dyadic model, under the indicated hypotheses. |
| `orbit_classes`, `lattice_classes`, `kernel_classes`, `all_degrees` | Independent cohomology from ordered commuting tuples, specialized to lattices, primitive kernels and dyadic slopes. |
| `not_fp_of_classes`, `kernel_not_fp`, `all_degrees_not_fp` | Dimension shifting and the resulting failures of finite resolutions. |
| `graph_not_fp`, `positive_not_fp`, `typeFP_of_le`, `positive_not_fp_of_le` | Positive monoid obstructions and truncation to lower degrees. |
| `hom_sigma_necessary`, `hom_sigma_stabilizers`, `dyadic_omission` | Homological exclusions on real rays and the dyadic path. |
| `transport_classes`, `proper_obstructions` | Isomorphism transport and obstructions on proper subgroups of prescribed index. |
| `raag_torsion_free`, `dyadic_torsion_free` | Torsion-freeness of graph groups and of the dyadic ambient groups. |
| `two_generators`, `fg`, `ambient_fg`, `kernel_fg` | Two generators for the dyadic group, then finite generation of the ambient group and kernels above weight one. |
| `fp_one_of_cayley`, `fp_one_of_fg`, `cayley_of_fp_one`, `fg_of_fp_one` | Characterizations of degree-one finiteness for monoids and groups. |
| `sigma_one_graph`, `sigma_one_formula`, `dyadic_kernel_fg`, `dyadic_sigma_one` | Degree-one sufficiency and the exact finite-generation and homological character tests. |
| `sharp_second_degree`, `fp_zero`, `first_two_drops`, `first_two_lengths` | The slope-one kernel, trivial augmentation cover, two strict homological drops and the first two exact homological lengths. |
| `fg_ker_iff_fp_one`, `discrete_hom_sigma_one` | An integral epimorphism has finitely generated kernel exactly when both signed nonnegative monoids have type $FP_1(R)$. |
| `translation_split`, `extra_character` | The integral translation lattice is a split quotient. The real exponent-sum character lies outside the translation subspace. |
| `T_generators`, `T_fg`, `no_lift_character` | Three generators suffice for the lift group, and every additive real character vanishes. |
| `typeFP_equiv`, `proper_family_transfer` | Isomorphism invariance and simultaneous transfer to proper cyclic covers. |
| `rational_dense`, `irrational_dense`, `irrational_gdelta`, `irrational_interior_empty`, `irrational_not_open` | Topological properties of the two sets of directions in coordinates. |
| `verified_extension`, `betti_realization` | Existence of the extension with all unconditional properties and the prescribed real character dimension. |
| `intersection_thin`, `verified_rank_two` | Empty interior of the homological intersection, two strict drops and the family of proper subgroups. |
| `extension_formula`, `full_reduction` | All degrees in arbitrary rank and the three questions in rank two, with the seven arguments now supplied by Geometry. |
| `countable_missed`, `limit_measure` | Given the character identification and all-degree formula, the exceptional rays form a countable null set for every measure vanishing on singletons. |
| `ray_density`, `all_strict` | Under the same hypotheses in rank at least two, both sets of rays are dense and both filtrations descend strictly at every step. |

## Sources and credits

- Yi Taifeng, *Strict descent of the BNSR invariants in every degree*, [research manuscript](paper/Schesler.pdf), 21 December 2026, Theorem 1 and Corollary 2.
- E. Schesler, [Some problems in geometric group theory](https://eduardschesler.de/Questions___homepage.pdf#page=3), Problem 3.2 (former PDF location, [online list under revision](https://eduardschesler.de/openproblems.html)). See also [The Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt-2.pdf#page=203), issue 21, Problem 21.119.
- P. H. Kropholler and A. Martino, [Graph-wreath products and finiteness conditions](https://arxiv.org/abs/1407.0302), Theorems A and B, Theorem 2.4 and Lemma 2.5. The discussion before Corollary 6.4 describes the dyadic action. For the intended Thompson group input see also [Brown](https://pi.math.cornell.edu/~kbrown/scan/1987.0044.0045.pdf) and [Cannon, Floyd and Parry](https://www.imo.universite-paris-saclay.fr/~emmanuel.breuillard/Cannon.pdf).
- J. Meier, H. Meinert and L. VanWyk, [Higher generation subgroup sets and the Σ-invariants of graph groups](https://ems.press/journals/cmh/articles/217). See also S. Witzel and M. C. B. Zaremsky, [The Σ-invariants of Thompson’s group F via Morse theory](https://arxiv.org/abs/1501.06682). These give context for the geometric hypotheses. They are not Lean dependencies.
- The proof of `extendSeed` modifies the back-and-forth argument in [Mathlib](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Order/CountableDenseLinearOrder.lean), copyright 2020 David Wärn, Apache-2.0. It starts with a prescribed finite partial isomorphism.
- The definition of `TypeF` adapts the CW formulation in [OpenAI’s UniversalFInfinity challenge](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/UniversalFInfinity.lean) to finite degrees. No theorem from that development is imported.
- I also consulted [OpenAI’s Brown construction](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/GroupTheory/UniversalGroup/BrownConstruction.lean) and [TauCeti’s cellular resolution](https://github.com/TauCetiProject/TauCeti/blob/fb8329992a763bea3e8cb743f54c2ff8d840dd44/TauCeti/AlgebraicTopology/Cellular/Resolution.lean) for related approaches. They supply no imported proof in this project.

## AI disclosure

GPT-6.3 Astra had access to Wolfram Alpha and Visual Studio Code and provided substantial assistance with developing the proof, writing the manuscript and preparing the Lean formalization. The author takes full responsibility for the contents of this work. Additional AI-assisted Lean development supplied the seven proofs, the unconditional assembly and the verification scripts in this package. Further assistance covered the module conversion, comparison targets, manuscript revision and formal check of the illustrated clique. Codex also assisted with the shorter proofs, their integration into the main theorems and the dependency check.

## Authorship and licence

Yi Taifeng is the author and responsible maintainer. No independent human review is claimed. The repository is released under the [Apache License 2.0](LICENSE).
