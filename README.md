# The full real character sphere and finiteness obstructions in Schesler’s problem

**Yi Taifeng** · Lean 4.37.1 · Mathlib v4.37.1 · Apache-2.0

This is a partial formalization of *Strict descent of the BNSR invariants in every degree*. The moving-cut extension has the prescribed full real character sphere. Its all-degree geometric finiteness and Sigma formulas remain conditional.

## What Lean proves for the extension

For each positive integer $d$, the construction in `Schesler.Circle` gives a finitely generated torsion-free group $G$ and a split epimorphism $p:G\to\mathbb Z^d$. The comparison target `verified_extension` states the unconditional results together as `VerifiedPart p`. The proof uses the specific group `Circle.G d` and projection `Circle.project d`.

- Every homomorphism from $G$ to the additive reals factors uniquely through $p$, including the zero map. The real character space has dimension $d$. Evaluation on the embedded basis is the continuous inverse of the coordinate parametrization. Passing to positive rays gives a homeomorphism with the unit sphere for the maximum norm. A group automorphism induces the antipodal involution.
- For each primitive integral vector $v$, let $q=\sum_i |v_i|$ and $K_v=\ker(vp)$. The map $vp$ is onto, and $K_v$ is finitely generated exactly when $q>1$. It fails $FP_q(R)$ for every nonzero commutative ring with identity.
- More generally, if $p^{-1}(D)$ is $FP_m(R)$ for a sublattice $D$, every nonzero integral covector of norm at most $m$ takes a nonzero value somewhere on $D$.
- On **all** real characters, membership in homological $\Sigma^m(G;R)$ excludes the primitive integral rays of norm at most $m$. The converse is proved in degree one. The intersection over all degrees has empty interior in coordinates. The density and countable-intersection results for the irrational directions are independent of any assertion that those directions belong to every invariant.
- For the same rank-two example, $\Sigma^0(G;R)\supsetneq\Sigma^1(G;R)\supsetneq\Sigma^2(G;R)$. The group has pairwise distinct proper subgroups of indices $n+2$ with epimorphisms onto the integers whose kernels are isomorphic to $K_{(n,1)}$. The target `verified_rank_two` includes these witnesses and their $FP_{n+1}$ failures.

### Why the extra character disappears

The earlier fixed-cut group `Ambient` admits a character summing Artin exponents. In the extension the second screw motion conjugates every Artin letter to its inverse. A real character is invariant under conjugation, so its value on each letter is zero. The first screw motion reflects the cut, interchanges the endpoints and negates the lamps. Transitivity makes all single-site values equal, so these vanish too. The Hantzsche–Wendt group is modeled by integral triples in half-unit coordinates. Its translation lattice has index four and it has no nonzero real character.

The dyadic lift group acts on dyadic rationals, with period-one equivariance and a finite piecewise linear description on each unit interval. The proof uses explicit identities in place of a simplicity theorem. Write $t_a$ for translation by $a$, $f$ for the periodized interval rotation and $f_R$ for its periodized right-half copy. Lean checks

$$
(t_{1/2}f)^3=t_2,\qquad (t_{1/4}f)^5=t_2,\qquad (t_{5/8}f_R)^3=t_2.
$$

Applying a character to the first two identities forces its value at $t_1$ to vanish. Dyadic divisibility then kills all translations. The third identity and generation of the interval group finish `no_lift_character`. The main factorization theorem also has a shorter proof using reflection invariance.

To transfer the obstruction, `includeExpanded_transversal` supplies four representatives of height zero. Restricting a finite free module along this inclusion gives a finite free module with four times the original rank. This applies both to kernels and to the nonnegative character monoids. It transports the direct cochain obstructions without a change of coefficients.

## What remains to prove

The comparison targets `extension_formula` and `full_reduction` prove implications. They give the full formulas for the same group and all three Schesler conclusions, respectively, **under seven mathematical hypotheses**. These are explicit theorem arguments. An axiom audit of an implication cannot establish its antecedent.

| Hypothesis | Missing proof |
| --- | --- |
| `DyadicAction.BrownInput` | Every nonempty finite power of the interval group has type $F_\infty$. |
| `AllF Circle.T` | The periodic dyadic lift group has type $F_\infty$. |
| `GraphWreathInput` | The clique-orbit criterion for geometric finiteness of an Artin semidirect product under the stated stabilizer assumptions. |
| `CentralActionInput` | The geometric Sigma inclusion from nonvanishing central elements of clique stabilizers. |
| `FIndexInput` | Geometric type $F_m$ passes from a finite-index subgroup to the whole group. |
| `SigmaIndexInput` | Geometric Sigma membership ascends from a finite-index restriction in the stated setting. |
| `ComparisonInput` | Type $F_m$ implies $FP_m(R)$, and geometric Sigma membership implies homological membership under the stated hypotheses. |

The additional consequences are expressed directly on the quotient by positive scaling. Under `VerifiedPart` and `AllDegrees`, `missed` consists of the rays that fail membership in some degree. Each integral covector contributes at most one exceptional ray. Countability gives measure zero for any measure on the ray space which vanishes on singletons. In rank at least two, both the set and its complement are dense. For strict inclusions in every degree, the ray represented by the vector with entries $m$ and $1$ in the first two coordinates and zeros elsewhere separates degrees $m$ and $m+1$.

Lean verifies the marked stabilizer reductions, clique criterion for the specific action, central witnesses, index-four subgroup description and their assembly. The reverse inclusion in homological Sigma in degrees above one, the full geometric theorem, and the measure claim have no unconditional proof in this project. No registry acceptance or independent human review is claimed.

## Earlier fixed-cut model

In the following sections $G_d$ denotes the earlier ordered model. Its obstruction proofs are also used in the circle construction. The theorem `extra_character` concerns this earlier model alone.

Fix the ordered dyadic action defined below. The group $G_d$ constructed in the proof is torsion-free and finitely generated for $d>0$. It carries a family of integral characters indexed by vectors $v$ in $\mathbb Z^d$. For each primitive $v$, the character is onto. Write $q=\|v\|_1$ and $K_v$ for its kernel. Lean proves the following without any assumed geometric finiteness criterion.

- $K_v$ is finitely generated exactly when $q>1$.
- Over **every nonzero commutative ring with identity** $R$, there are infinitely many independent classes in $H^q(K_v;R)$ with trivial coefficients. In particular, $K_v$ fails $FP_q(R)$.
- Every positive real multiple of the character fails the homological $\Sigma^m(G_d;R)$ test for every $m\ge q$. In degree one this exclusion is exact on the subspace of translation characters.
- For $d=2$ and $v=(n,1)$, the same group realizes these obstructions for all $n\ge0$. The cohomology and kernel $FP_{n+1}$ obstructions persist on the kernels of epimorphisms of pairwise distinct proper subgroups of indices $n+2$.
- In this group $\Sigma^0(G_2;R)\supsetneq\Sigma^1(G_2;R)\supsetneq\Sigma^2(G_2;R)$, witnessed by $(0,1)$ and $(1,1)$. The two kernels have exact homological finiteness lengths zero and one. The proof establishes the inclusions themselves by truncating resolutions.

The homological test used here is $FP_m$ of the trivial module over the monoid ring of the nonnegative half of a character. The definition makes sense for these groups in all degrees. A claim that the ambient group itself has type $F_\infty$ would require additional work.

**Scope of the Schesler conclusion.** This is a partial formalization of *Strict descent of the BNSR invariants in every degree*. The geometric conclusion covering all three questions is a proved implication. Its exact statement in the namespace `Schesler` is

```lean
theorem schesler_three (brown : DyadicAction.BrownInput) (km : GraphWreathInput)
    (disc : DiscreteInput) (suff : CentralActionInput) :
    ThreeProperties (Ambient DyadicAction.action 2)
```

The predicate `ThreeProperties` requires `AllF`, a separating character for every pair of successive degrees, failure of relative openness of the all-degree intersection, and the proper finite-index family in the same group. The separating character belongs in degree $m$ and fails in degree $m+1$. The proof gives an exact conditional formula on the translation subspace. It does not separately establish general monotonicity of the geometric definition on all real characters.

All four inputs are undischarged mathematical hypotheses. In particular, the obstruction for $K_{(n,1)}$ does not prove the positive $F_n$ bound. The full Schesler problem and Kourovka 21.119 are not solved unconditionally by this repository.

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

For example, degree 1 excludes 0, and degree 2 also excludes 1 and −1. In every degree $m\ge0$, the slope m belongs to $C_m$ and drops out of $C_{m+1}$. The intersection is the set of irrational numbers. Lean proves that it is dense, has empty interior and is not open in the real line. These sets are defined by stabilizers. Homological membership implies this test, and in degree one it is equivalent to the test. The analogous all-degree geometric equivalence is conditional.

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

To obstruct a resolution, contract a cocycle on a free cover by inserting the group coordinate of a basis element. Restrict to the kernel. If a combination there were a coboundary, extend its primitive using a linear retraction conjugated by the first vertex. Subtracting that boundary allows descent to the original module. Thus independence survives the degree shift. In degree zero, evaluation on finitely many generators contradicts the strong rank condition.

For a nonnegative monoid, the proof uses an additional support condition. Move a test clique to character values tending to minus infinity. Every positive translate of a fixed tuple eventually misses its support. This uniform vanishing survives each degree shift. At degree zero a single nonzero class would then vanish on all translates of a finite set of generators. This proves nonmembership directly, without a geometric comparison theorem.

For the degree-one converse, the proof uses connectivity of a right Cayley graph after forgetting edge directions. Positive powers of a central actor raise walks above height zero. A nonzero stabilizer value lets the proof choose positive transport to every required vertex.

For an arbitrary epimorphism to the integers, the degree-one discrete criterion is proved separately. Choose an element mapping to one. In each half-monoid, projecting a walk to its horizontal component expresses the kernel using translates of a finite set by powers of this element. The two signs give opposite bounds. A finite band of conjugates then generates the kernel. The converse uses a generating set for the kernel together with a lift of the positive generator. This argument concerns $FP_1$ and the monoid definition of homological Sigma.

## Geometric inputs for the earlier model

The definition `TypeF G m` uses a connected Hausdorff CW complex with fundamental group isomorphic to G, a surjective covering map from a contractible space, and finitely many cells in every dimension through m. The definition `AllF G` means that this holds for every m. Its witnesses may vary with m. This distinction matters when comparing it with a formulation using one classifying space.

| Open Lean input | Exact obligation and intended source |
| --- | --- |
| `DyadicAction.BrownInput` | Show that each nonempty finite power of the dyadic group satisfies `AllF`. The action, finite generation and stabilizer isomorphisms have been proved independently. |
| `GraphWreathInput` | For a graph action whose pointwise stabilizers of all finite tuples satisfy `AllF`, prove that the Artin semidirect product has type $F_m$ exactly when ordered clique orbits are finite through size $m$. |
| `DiscreteInput` | For an epimorphism to the integers from an `AllF` group, membership of both signs in geometric Sigma in degree $m$ implies type $F_m$ of the kernel. |
| `CentralActionInput` | Under the stated ambient, orbit and stabilizer assumptions, a character nonzero on the centre of each clique stabilizer through $m$ gives membership of the lifted character in geometric Sigma. |

`InSigma` uses nonzero additive real characters. In positive degree it asks for a nonempty, free, proper cellular model of dimension at most $m$ with finitely many cell orbits, connectivity through $m-1$, and a continuous equivariant height. Maps of spheres of dimensions below $m$ in a superlevel must become nullhomotopic in a uniformly lower superlevel. The proof checks the scaling and isomorphism rules for this formulation. `LimitOpen` tests relative openness in the pointwise topology of nonzero characters.

The proof uses the complete graph on the complement of a marked finite set to identify the corresponding Artin group with the integer lamps there. It deduces the required marked subgroup statement from the ordered action and graph-wreath criterion. For a tuple of arrows, the endpoint values and translation coordinates give a homomorphism on its stabilizer. The kernel is the marked group. Each image element has a central lift supported on the marked endpoints together with its translation. Splitting off cyclic images one coordinate at a time yields the finiteness claim, using the one-vertex graph for products with the integers. This part requires no additional extension-closure assumption.

The restriction to an acting subgroup K is handled by an explicit isomorphism between the Artin product for the restricted action and the preimage of K. Applying this to the lattice subgroups gives the conditional finiteness threshold. Finally, for an epimorphism $\chi:G\to\mathbb Z$, the subgroup $\chi^{-1}((n+2)\mathbb Z)$ has index $n+2$. Dividing the restricted character by $n+2$ preserves the kernel up to isomorphism.

The exponent-sum character in the fixed-cut construction is nonzero on an Artin generator where every translation character vanishes. The involution in the moving-cut group rules this out. The two constructions have different character spaces.

## Guide to all compared declarations

All names below have prefix `Schesler.`. The last eight rows are in the namespace `Schesler.Circle`. Read `Challenge.lean` for the exact statements and `Solution.lean` for their proofs.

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
| `sigma_nonvanishing`, `sigma_formula` | The conditional geometric equivalence and the excluded rays on translation characters. |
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
| `extension_formula`, `full_reduction` | All degrees in arbitrary rank and the three questions in rank two, conditional on the seven inputs above. |
| `countable_missed`, `limit_measure` | Given the character identification and all-degree formula, the exceptional rays form a countable null set for every measure vanishing on singletons. |
| `ray_density`, `all_strict` | Under the same hypotheses in rank at least two, both sets of rays are dense and both filtrations descend strictly at every step. |

## Building and reviewing

From the project root with the pinned Lean toolchain available, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

For a fresh checkout on a system supporting the required sandbox, run `lake comparator` with the supplied `comparator.json`. The 104 deliberate statement holes in `Challenge.lean` are the comparison targets. The Solution imports Mathlib directly and contains no holes or additional axioms. [VERIFICATION.md](VERIFICATION.md) records the local checks, including their environment limits.

## Sources and credits

- Yi Taifeng, *Strict descent of the BNSR invariants in every degree*, research draft, 21 December 2026, sections 1 and 3–6.
- E. Schesler, [Some problems in geometric group theory](https://eduardschesler.de/Questions___homepage.pdf#page=3), Problem 3.2. See also [The Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt-2.pdf#page=203), issue 21, Problem 21.119.
- P. H. Kropholler and A. Martino, [Graph-wreath products and finiteness conditions](https://arxiv.org/abs/1407.0302), Theorems A and B, Theorem 2.4 and Lemma 2.5. The discussion before Corollary 6.4 describes the dyadic action. For the intended Thompson group input see also [Brown](https://pi.math.cornell.edu/~kbrown/scan/1987.0044.0045.pdf) and [Cannon, Floyd and Parry](https://www.imo.universite-paris-saclay.fr/~emmanuel.breuillard/Cannon.pdf).
- J. Meier, H. Meinert and L. VanWyk, [Higher generation subgroup sets and the Σ-invariants of graph groups](https://ems.press/journals/cmh/articles/217). See also S. Witzel and M. C. B. Zaremsky, [The Σ-invariants of Thompson’s group F via Morse theory](https://arxiv.org/abs/1501.06682). These give context for the geometric hypotheses. They are not Lean dependencies.
- The proof of `extendSeed` modifies the back-and-forth argument in [Mathlib](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Order/CountableDenseLinearOrder.lean), copyright 2020 David Wärn, Apache-2.0. It starts with a prescribed finite partial isomorphism.
- The definition of `TypeF` adapts the CW formulation in [OpenAI’s UniversalFInfinity challenge](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/UniversalFInfinity.lean) to finite degrees. No theorem from that development is imported.
- I also consulted [OpenAI’s Brown construction](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/GroupTheory/UniversalGroup/BrownConstruction.lean) and [TauCeti’s cellular resolution](https://github.com/TauCetiProject/TauCeti/blob/fb8329992a763bea3e8cb743f54c2ff8d840dd44/TauCeti/AlgebraicTopology/Cellular/Resolution.lean) for related approaches. They supply no imported proof in this project.

## AI disclosure

GPT-6.3 Astra had access to Wolfram Alpha and Visual Studio Code and provided substantial assistance with developing the proof, writing the manuscript and preparing the Lean formalization. The author takes full responsibility for the contents of this work.

## Authorship and licence

Yi Taifeng is the author and responsible maintainer. No independent human review is claimed. The repository is released under the [Apache License 2.0](LICENSE).
