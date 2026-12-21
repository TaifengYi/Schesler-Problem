# Clique orbits, stabilizer rays and a conditional reduction of Schesler’s problem

**Yi Taifeng** · Lean 4.37.1 · Mathlib v4.37.1 · Apache-2.0

**Scope.** This is a partial formalization of *Strict descent of the BNSR invariants in every degree* (research draft, 21 December 2026). The clique-orbit and stabilizer results below are proved in Lean. The group finiteness conclusion has two unproved premises. The project does not establish the full BNSR theorem or an unconditional solution of Schesler’s problem.

The exact last statement in the namespace `Schesler` is

```lean
theorem schesler_reduction (input : OrderInput) (km : GraphWreathInput) :
    SingleGroup ∧ ProperFamily
```

The proof of this implication is complete. The arguments `input` and `km` are mathematical hypotheses, and the axiom audit does not discharge them.

## What is proved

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

For example, degree 1 excludes 0, and degree 2 also excludes 1 and −1. In every degree $m\ge0$, the slope m belongs to $C_m$ and drops out of $C_{m+1}$. The intersection is the set of irrational numbers. Lean proves that it is dense, has empty interior and is not open in the real line. The sets here are defined by stabilizers. Identifying them with BNSR invariants requires further mathematics.

## Why the thresholds occur

A set of arrows is balanced if its tails and heads give the same set. The difference equations for a gauge have a solution precisely when the right-hand sides sum to zero on every balanced subset. The proof removes a leaf when the endpoints are unbalanced. In the balanced case it removes an equation, solves the smaller system and recovers the last equation by summation.

A clique has at most one nonascending arrow. Every directed cycle must use it. A nonempty balanced subset therefore has nonzero colour sum, with positive distinguished coordinate and one-norm at most its size. The label sum around it is unchanged by gauges. Translations change that sum by pairing with the colour sum. A nonzero image in the integers leaves only finitely many residue classes. The proof encodes these residues together with the endpoint configuration and colours.

Conversely, a short nonzero integral vector, after a possible sign change, can be written as a sequence of signed coordinate steps with a positive distinguished step last. A cyclic ordering of this many endpoints realizes the steps as a clique. If the vector annihilates D, varying one label gives infinitely many orbits. This explains why the first obstruction occurs at the one-norm.

For the real calculation, Lean determines the projected stabilizer and solves the separation problem on the integral lattice. It normalizes integral covectors using a generator of the image of the pairing. Allowing either sign converts the union of real lines to the stated union of positive primitive rays.

## What remains conditional

The definition `TypeF G m` uses a connected Hausdorff CW complex with fundamental group isomorphic to G, a surjective covering map from a contractible space, and finitely many cells in every dimension through m. The definition `AllF G` means that this holds for every m. Its witnesses may vary with m. This distinction matters when comparing it with a formulation using one classifying space.

| Open Lean input | Exact obligation and intended source |
| --- | --- |
| `OrderInput` | Exhibit one infinite ordered action with finitely many orbits on tuples of each length, whose pointwise stabilizer of every finite set, including the empty set, satisfies `AllF`. The intended model is Thompson’s group F on the interior dyadic rationals. The order action, the stabilizer identifications and their CW finiteness have not been supplied in Lean. |
| `GraphWreathInput` | For any simple graph action whose pointwise stabilizers of **all finite tuples** satisfy `AllF`, prove that the Artin semidirect product has type $F_m$ exactly when ordered clique orbits are finite through size m. This is the cyclic vertex case suggested by Kropholler and Martino. A Lean derivation from their theorems, including the low degrees and the passage between setwise and pointwise stabilizers, is missing. |

The proof uses the complete graph on the complement of a marked finite set to identify the corresponding Artin group with the integer lamps there. It deduces the required marked subgroup statement from the two inputs. For a tuple of arrows, the endpoint values and translation coordinates give a homomorphism on its stabilizer. The kernel is the marked group. Each image element has a central lift supported on the marked endpoints together with its translation. Splitting off cyclic images one coordinate at a time yields the finiteness claim, using the one-vertex graph for products with the integers. This part requires no additional extension-closure assumption.

The restriction to an acting subgroup K is handled by an explicit isomorphism between the Artin product for the restricted action and the preimage of K. Applying this to the lattice subgroups gives the conditional finiteness threshold. Finally, for an epimorphism $\chi:G\to\mathbb Z$, the subgroup $\chi^{-1}((n+2)\mathbb Z)$ has index $n+2$. Dividing the restricted character by $n+2$ preserves the kernel up to isomorphism.

The resulting conditional `SingleGroup` supplies one group of type $F_\infty$ and epimorphisms with kernels of type $F_n$ but not $F_{n+1}$ for every natural number n, including zero. The conditional `ProperFamily` additionally requires pairwise distinct proper subgroups of index $n+2$. This would give Schesler’s Problem 3.2(3) and Kourovka 21.119. The concrete rational order action used in the unconditional calculation supplies no proof of `OrderInput`.

## Guide to all compared declarations

All names below have prefix `Schesler.`. Read `Challenge.lean` for the exact statements and `Solution.lean` for their proofs.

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
| `schesler_reduction` | The two displayed external inputs imply both group-existence statements. |

For arbitrary sets of order maps, the pattern statements use `Few`, a finite colouring whose same-colour pairs are related. When the relation comes from a group action this is equivalent to finiteness of the orbit set. A primitive covector is defined by an integral Bézout witness. The degree and dimension parameters are natural numbers.

## Relationship to the manuscript

The proof adapts the labelled arrows and cycle calculation of sections 3–4 to one fixed cut. It uses a general ordered action in place of the circle construction. The graph-wreath criterion is left as a hypothesis in place of the manuscript’s cellular and cohomological arguments. The finite-index argument is from section 1.

Sections 5–6 require extra work to realize the full character sphere and compute its invariants. This project does not prove the torsion-free extension, the exact first Betti number, the BNSR comparison, any homological $FP_m(R)$ conclusion, or the claims about measure or dimension. In particular it leaves Problem 3.2(1) and (2) open within this formalization.

## Building and reviewing

From the project root with the pinned Lean toolchain available, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

For a fresh checkout on a system supporting the required sandbox, run `lake comparator` with the supplied `comparator.json`. The 25 deliberate statement holes in `Challenge.lean` are the comparison targets. The Solution imports Mathlib directly and contains no holes or additional axioms. [VERIFICATION.md](VERIFICATION.md) records the local checks, including their environment limits.

## Sources and credits

- Yi Taifeng, *Strict descent of the BNSR invariants in every degree*, research draft, 21 December 2026, sections 1 and 3–6.
- E. Schesler, [Some problems in geometric group theory](https://eduardschesler.de/Questions___homepage.pdf#page=3), Problem 3.2. See also [The Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt-2.pdf#page=203), issue 21, Problem 21.119.
- P. H. Kropholler and A. Martino, [Graph-wreath products and finiteness conditions](https://arxiv.org/abs/1407.0302), Theorems A and B, Theorem 2.4 and Lemma 2.5. The discussion before Corollary 6.4 describes the dyadic action. For the intended Thompson group input see also [Brown](https://pi.math.cornell.edu/~kbrown/scan/1987.0044.0045.pdf) and [Cannon, Floyd and Parry](https://www.imo.universite-paris-saclay.fr/~emmanuel.breuillard/Cannon.pdf).
- The proof of `extendSeed` modifies the back-and-forth argument in [Mathlib](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Order/CountableDenseLinearOrder.lean), copyright 2020 David Wärn, Apache-2.0. It starts with a prescribed finite partial isomorphism.
- The definition of `TypeF` adapts the CW formulation in [OpenAI’s UniversalFInfinity challenge](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/UniversalFInfinity.lean) to finite degrees. No theorem from that development is imported.

## AI disclosure

GPT-6.3 Astra had access to Wolfram Alpha and Visual Studio Code and provided substantial assistance with developing the proof, writing the manuscript and preparing the Lean formalization. The author takes full responsibility for the contents of this work.

## Authorship and licence

Yi Taifeng is the author and responsible maintainer. No independent human review is claimed. The repository is released under the [Apache License 2.0](LICENSE).
