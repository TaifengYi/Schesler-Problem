# Guide to the all-degree proof

Start with [Geometry.lean](Geometry.lean). The theorem `Schesler.seven_inputs` is the conjunction of the original seven obligations. The proof of `Schesler.Circle.full_solution` combines the structural results, the two degree formulas and `rank_two_solution` directly on `Circle.G 2`. The [manuscript guide](paper/Verification.md) gives the correspondence by section. For the exact definitions of the target properties, see `TypeF`, `InSigma`, `ThreeProperties`, `Resolution.TypeFP`, `Resolution.HomSigma`, `Circle.VerifiedPart` and `Circle.AllDegrees` across [SolutionCore.lean](SolutionCore.lean) and [Solution.lean](Solution.lean).

## 1. CW models and finite index

The definition of $F_m$ uses a connected Hausdorff CW space with contractible cover and finitely many cells through dimension $m$. The proof needs to move between this definition and highly connected spaces with free cellular actions.

- [CoverCW.lean](CoverCW.lean), [CoverAction.lean](CoverAction.lean) and [QuotientCW.lean](QuotientCW.lean) handle covers, actions and quotients. [SphereLower.lean](SphereLower.lean) and [SkeletonFills.lean](SkeletonFills.lean) give the skeleton connectivity required by `TypeF.finiteSigmaModel`.
- [FIndex.lean](FIndex.lean) gives the characterization by finite attachment tests. The construction in [StageConclusion.lean](StageConclusion.lean) passes to a union with stable skeleta. A sphere lands in a finite stage. Restricting to the finite-index subgroup bounds the number of subgroup orbits, so finite attachment tests there supply tests for the whole group. This proves `f_index`.
- [TypeFModel.lean](TypeFModel.lean) gives the equivalence `typeF_iff_model`. [SigmaAscent.lean](SigmaAscent.lean) constructs controlled homotopies between models. Cocompactness bounds the loss of height uniformly on the required skeleta. [SigmaIndex.lean](SigmaIndex.lean) uses these results to prove `sigma_index`.

The statement `AllF G` in this development quantifies over finite degrees. The witness is allowed to depend on the degree.

## 2. Brown finiteness and the lift group

[BrownForest.lean](BrownForest.lean) and [BrownCW.lean](BrownCW.lean) develop the dyadic forest model and its ordered complex. The ambient filling is reduced to a bounded level by removing vertices of maximal height. The descending links are controlled by matchings in a path. The quantitative lemma `matching_fills` in [BrownMatching.lean](BrownMatching.lean) applies when the number of edges is at least $3m+1$. See [BrownDelete.lean](BrownDelete.lean) for the link attachment argument and [BrownLevels.lean](BrownLevels.lean) for the descent. [BrownProduct.lean](BrownProduct.lean) passes from a single factor to all nonempty finite powers.

[CircleQuotient.lean](CircleQuotient.lean) identifies the central kernel of the reduction modulo one and the pointwise stabilisers in the quotient group. [CircleActionF.lean](CircleActionF.lean) builds the action on flags of nonempty finite sets. The interval result and the tuple orbits yield finiteness for the circle group. [ShortExtension.lean](ShortExtension.lean) proves closure of $F_m$ under extensions and handles the infinite cyclic kernel. [CircleLiftShort.lean](CircleLiftShort.lean) then gives `Circle.Thompson.lift_via_extension`. The earlier `Circle.lift_all` in [CheckedInputs.lean](CheckedInputs.lean) uses [LiftComplex.lean](LiftComplex.lean) independently.

## 3. Graph-wreath groups and geometric Sigma

[WallLength.lean](WallLength.lean) proves that distinct signed directions decreasing word length form a clique and that only finitely many such directions exist. [CubeAlgebra.lean](CubeAlgebra.lean) permits a cube to be based at any one of its vertices. These facts are used in the following order.

1. [FiniteCube.lean](FiniteCube.lean) projects a compact sphere to a finite induced graph on which inclusion recovers the sphere. In that graph a finite word ball contains every corner in its support and is closed under descending steps.
2. [CubeFill.lean](CubeFill.lean) removes a longest vertex. Cubes incident to that vertex are treated in increasing order of size. The singleton link uses the skeleton of a simplex. For larger cubes the proof uses the faces away from the removed vertex. Inclusion transports the resulting filling back to the original graph.
3. [CubeAction.lean](CubeAction.lean) and [CubeFlags.lean](CubeFlags.lean) supply the action and orbit counts. [FlagCentre.lean](FlagCentre.lean) identifies the normal kernel of the action on the corners of the largest cube in each flag. The geometric action criterion gives the sufficient direction of graph-wreath finiteness.
4. `Short.normal_coset_product` takes a product of conjugates over the quotient by that kernel. [SigmaAction.lean](SigmaAction.lean) uses positive central translations to raise heights in the stabiliser models. Cellular induction gives controlled fillings. The two arguments meet in `flag_action`.
5. [TupleComparison.lean](TupleComparison.lean) constructs the forward and reverse chain maps and the homotopy for Lemma 4. [GraphNecessary.lean](GraphNecessary.lean) applies the uniform vanishing test to a finite partial free resolution. The comparison in the next section supplies that resolution from $F_m$. This proves the necessary direction of `GraphWreathInput`.

## 4. From geometric to homological finiteness

The main bridge uses the same chain argument for the group itself and for the monoid on which a character is nonnegative. A tuple has a finite displacement bound $S$ if $x^{-1}y$ belongs to $S$ for every pair of entries. The controlled filling criterion in [RipsDefs.lean](RipsDefs.lean) asks for a finite bound $T$ that works for **all** cycles of the prescribed length and bound $S$.

**Geometry.** [CoarseLabel.lean](CoarseLabel.lean) labels points equivariantly with a bounded height error. Finite coloring in [RipsColor.lean](RipsColor.lean) produces an ordered complex with a free action. [RipsMap.lean](RipsMap.lean) maps its skeleton to the geometric model. [ControlledHomotopy.lean](ControlledHomotopy.lean) and [ControlledFlag.lean](ControlledFlag.lean) extend homotopies with a uniform lower height bound. In [RipsGeometric.lean](RipsGeometric.lean) a common right translation brings the labels into the monoid. It conjugates a finite displacement set to another finite set. For zero height the monoid is the whole group.

**Subdivision.** [RipsMesh.lean](RipsMesh.lean) proves small-mesh filling in a convex simplex by the prism identity and an affine contraction. [RipsSubdivide.lean](RipsSubdivide.lean) constructs a chain map face by face. [RipsCarrier.lean](RipsCarrier.lean) compares the subdivided labels to the original tuple by coning the discrepancy inside each face. [RipsTemporal.lean](RipsTemporal.lean) transports the small chains through time. The subdivision scale can depend on the finite cycle, while the displacement bound in [RipsBridge.lean](RipsBridge.lean) is uniform. This distinction gives the quantifier order in `Criterion`.

**Resolution.** [RipsNorm.lean](RipsNorm.lean) normalizes bounded tuples under monoid translation. [RipsFP.lean](RipsFP.lean) advances from one kernel in a free resolution to the next. Each kernel element is represented by a bounded cycle and is recovered from a filling up to a term factoring through a finite free module. The uniform displacement bound gives finitely many normalized tuples in the next degree. [RipsComparison.lean](RipsComparison.lean) concludes both implications of `Circle.ComparisonInput` over every nonzero commutative coefficient ring.

## 5. The final cases

[LiftEndpoints.lean](LiftEndpoints.lean) proves the translation identities by following the affine pieces on the line. [CharacterShort.lean](CharacterShort.lean) uses these identities to identify the character space. [ShortObstruction.lean](ShortObstruction.lean) gives the negative implications for the subgroup and character formulas by restriction to index four. It also derives the three conclusions for the same group from the two formulas. [ProofRoutes.lean](ProofRoutes.lean) traces the proofs used in the final statements.

## 6. What the checks distinguish

The proof path for the moving-cut group uses all seven inputs. The separate [FixedCut.lean](FixedCut.lean) argument uses direct homological exclusions on the translation subspace. The older general two-sign statement `DiscreteInput` does not occur as an assumption of either final solution. The fixed-cut group has an extra character. The full-character assertion belongs to the moving-cut extension.

The formal checks certify the displayed Lean definitions and proofs. A mathematical review can focus on the correspondence of those definitions with the intended formulations, especially the CW convention for $F_m$, the superlevel version of geometric Sigma and the positive-monoid version of homological Sigma.
