# Guide to the all-degree proof

Start with [Geometry.lean](Geometry.lean). The theorem `Schesler.seven_inputs` is the conjunction of the original seven obligations. The proof of `Schesler.Circle.full_solution` applies `full_reduction` to the seven closed terms. The theorem `rank_two_solution` also gives the conclusion directly for `Circle.G 2`. For the exact definitions of the target properties, see `TypeF`, `InSigma`, `ThreeProperties`, `Resolution.TypeFP`, `Resolution.HomSigma`, `Circle.VerifiedPart` and `Circle.AllDegrees` across [SolutionCore.lean](SolutionCore.lean) and [Solution.lean](Solution.lean).

## 1. CW models and finite index

The definition of $F_m$ uses a connected Hausdorff CW space with contractible cover and finitely many cells through dimension $m$. The proof needs to move between this definition and highly connected spaces with free cellular actions.

- [CoverCW.lean](CoverCW.lean), [CoverAction.lean](CoverAction.lean) and [QuotientCW.lean](QuotientCW.lean) handle covers, actions and quotients. [SphereLower.lean](SphereLower.lean) and [SkeletonFills.lean](SkeletonFills.lean) give the skeleton connectivity required by `TypeF.finiteSigmaModel`.
- [FIndex.lean](FIndex.lean) gives the characterization by finite attachment tests. The construction in [StageConclusion.lean](StageConclusion.lean) passes to a union with stable skeleta. A sphere lands in a finite stage. Restricting to the finite-index subgroup bounds the number of subgroup orbits, so finite attachment tests there supply tests for the whole group. This proves `f_index`.
- [TypeFModel.lean](TypeFModel.lean) gives the equivalence `typeF_iff_model`. [SigmaAscent.lean](SigmaAscent.lean) constructs controlled homotopies between models. Cocompactness bounds the loss of height uniformly on the required skeleta. [SigmaIndex.lean](SigmaIndex.lean) uses these results to prove `sigma_index`.

The statement `AllF G` in this development quantifies over finite degrees. The witness is allowed to depend on the degree.

## 2. Brown finiteness and the lift group

[BrownForest.lean](BrownForest.lean) and [BrownCW.lean](BrownCW.lean) develop the dyadic forest model and its ordered complex. The ambient filling is reduced to a bounded level by removing vertices of maximal height. The descending links are controlled by matchings in a path. The quantitative lemma `matching_fills` in [BrownMatching.lean](BrownMatching.lean) applies when the number of edges is at least $3m+1$. See [BrownDelete.lean](BrownDelete.lean) for the link attachment argument and [BrownLevels.lean](BrownLevels.lean) for the descent. [BrownProduct.lean](BrownProduct.lean) passes from a single factor to all nonempty finite powers.

[LiftComplex.lean](LiftComplex.lean) realizes simplices on dyadic points lying in a closed interval of length one. It checks continuity of the contraction in the weak topology, the cell orbits and the stabilizers. The latter reduce to the interval group calculation. [ActionAssemble.lean](ActionAssemble.lean) and [Compression.lean](Compression.lean) prove the action criterion used at this step. [CheckedInputs.lean](CheckedInputs.lean) joins the results into `brown_input` and `Circle.lift_all`.

## 3. Graph-wreath groups and geometric Sigma

[WallLength.lean](WallLength.lean) proves that distinct signed directions decreasing word length form a clique and that only finitely many such directions exist. [CubeAlgebra.lean](CubeAlgebra.lean) permits a cube to be based at any one of its vertices. These facts are used in the following order.

1. [CubeIdeal.lean](CubeIdeal.lean) places any finite family of vertices inside a finite family closed under downward steps.
2. [CubeFill.lean](CubeFill.lean) removes a longest vertex. Cubes incident to that vertex are treated in increasing order of size. The singleton link uses the skeleton of a simplex. For larger cubes the proof uses the faces away from the removed vertex. Compact support then gives the required filling for the full complex.
3. [CubeAction.lean](CubeAction.lean) and [CubeFlags.lean](CubeFlags.lean) supply finite orbit counts and identify finite-index subgroups of flag stabilizers. The CW action criterion now proves the sufficient direction of graph-wreath finiteness.
4. [CentralIndex.lean](CentralIndex.lean) transfers a nonzero central character value across finite index. A power belongs to the normal core, and the product of its conjugates gives the required central element. [SigmaAction.lean](SigmaAction.lean) uses a positive central translation to raise heights in the stabilizer models. The cellular induction gives controlled fillings. [CubeAssemble.lean](CubeAssemble.lean) proves the precise `CentralActionInput`.
5. [GraphNecessary.lean](GraphNecessary.lean) uses the ordered clique obstruction to derive the orbit test from a finite partial free resolution. The comparison in the next section supplies that resolution from $F_m$. This establishes the necessary direction of `GraphWreathInput` without assuming the graph-wreath conclusion in the comparison proof.

## 4. From geometric to homological finiteness

The main bridge uses the same chain argument for the group itself and for the monoid on which a character is nonnegative. A tuple has a finite displacement bound $S$ if $x^{-1}y$ belongs to $S$ for every pair of entries. The controlled filling criterion in [RipsDefs.lean](RipsDefs.lean) asks for a finite bound $T$ that works for **all** cycles of the prescribed length and bound $S$.

**Geometry.** [CoarseLabel.lean](CoarseLabel.lean) labels points equivariantly with a bounded height error. Finite coloring in [RipsColor.lean](RipsColor.lean) produces an ordered complex with a free action. [RipsMap.lean](RipsMap.lean) maps its skeleton to the geometric model. [ControlledHomotopy.lean](ControlledHomotopy.lean) and [ControlledFlag.lean](ControlledFlag.lean) extend homotopies with a uniform lower height bound. In [RipsGeometric.lean](RipsGeometric.lean) a common right translation brings the labels into the monoid. It conjugates a finite displacement set to another finite set. For zero height the monoid is the whole group.

**Subdivision.** [RipsMesh.lean](RipsMesh.lean) proves small-mesh filling in a convex simplex by the prism identity and an affine contraction. [RipsSubdivide.lean](RipsSubdivide.lean) constructs a chain map face by face. [RipsCarrier.lean](RipsCarrier.lean) compares the subdivided labels to the original tuple by coning the discrepancy inside each face. [RipsTemporal.lean](RipsTemporal.lean) transports the small chains through time. The subdivision scale can depend on the finite cycle, while the displacement bound in [RipsBridge.lean](RipsBridge.lean) is uniform. This distinction gives the quantifier order in `Criterion`.

**Resolution.** [RipsNorm.lean](RipsNorm.lean) normalizes bounded tuples under monoid translation. [RipsFP.lean](RipsFP.lean) advances from one kernel in a free resolution to the next. Each kernel element is represented by a bounded cycle and is recovered from a filling up to a term factoring through a finite free module. The uniform displacement bound gives finitely many normalized tuples in the next degree. [RipsComparison.lean](RipsComparison.lean) concludes both implications of `Circle.ComparisonInput` over every nonzero commutative coefficient ring.

## 5. What the checks distinguish

The proof path for the moving-cut group uses all seven inputs. The separate [FixedCut.lean](FixedCut.lean) argument uses direct homological exclusions on the translation subspace. The older general two-sign statement `DiscreteInput` does not occur as an assumption of either final solution. The fixed-cut group has an extra character. The full-character assertion belongs to the moving-cut extension.

The formal checks certify the displayed Lean definitions and proofs. A mathematical review can focus on the correspondence of those definitions with the intended formulations, especially the CW convention for $F_m$, the superlevel version of geometric Sigma and the positive-monoid version of homological Sigma.
