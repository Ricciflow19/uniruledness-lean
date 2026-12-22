import Uniruledness.AbelianCover.CoverCoordinateSplitting
import Uniruledness.AbelianCover.ExceptionalWallSimultaneousFrames
import Uniruledness.AbelianCover.SchemeLineChernPullback
import Uniruledness.AbelianCover.WallChernTraceAnyAffineCover
import Uniruledness.AppendixA.ToricSeparated

/-!
# Wall pairing of the geometric exceptional classes in derived cohomology
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalDerivedPairBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance exceptionalDerivedPairHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first derived cotangent Chern representatives of the actual
exceptional divisors have the diagonal pairing with their lifted walls. -/
theorem hBranchNormalization_exceptionalDerivedChernWallPairing
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    let f := p ≫ toricStructureMap K
    letI := schemeModuleGroundLinear K f
    ∃ (s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z))
      (c : ULift.{u} CoverCharacter → (wallCurve K 0 ⟶ Z))
      (n : ℕ) (U : Fin n → Z.Opens),
      (∀ g, IsClosedImmersion (s g)) ∧ (∀ g, s g ≫ p = rayBoundaryInclusion K 0) ∧
      (∀ g, IsClosedImmersion (c g)) ∧ (∀ g, c g ≫ p = wallCurveInclusion K 0) ∧
      ∃ (hU : iSup U = ⊤) (hA : ∀ T : Finset (Fin n), T.Nonempty → IsAffineOpen (T.inf U))
        (E : ∀ g i, (closedSubschemeIdealModule (s g).ker).restrict (U i).ι ≅ structureModule (U i).toScheme),
        ∃ (a : ULift.{u} CoverCharacter → moduleHOne (schemeRelativeCotangentSheaf K f))
          (l : ULift.{u} CoverCharacter → moduleHOne (schemeRelativeCotangentSheaf K f) →ₗ[K] K),
          (∀ g, a g = -schemeLineFrameDerivedChernClass K f
            (closedSubschemeIdealModule (s g).ker) U hA hU
            (fun i => schemeLineFrameOfTrivialization _ (U i) (E g i))) ∧
          (∀ g h, l g (a h) = if g = h then -2 else 0) ∧ LinearIndependent K a ∧
          (∀ g, ∃ (hg : IsClosedImmersion (c g)) (hGround : c g ≫ f = wallStructureMap K 0),
            letI := hg
            letI := schemeModuleGroundLinear K (c g ≫ f)
            l g = (wallDerivedCotangentTraceOfGround K 0 (c g ≫ f) hGround).comp
              (affineCoverCotangentDerivedHOnePullback K f (c g) U hA hU)) := by
  let Z := toricKummerCover K (hBranchRatio K)
  let p := toricKummerCoverMap K (hBranchRatio K)
  let f := p ≫ toricStructureMap K
  letI := schemeModuleGroundLinear K f
  letI : IsFinite p := toricKummerCoverMap_isFinite K (hBranchRatio K)
  letI : IsSeparated (toricStructureMap K) := toricStructureMap_separated K
  letI : IsSeparated f := inferInstanceAs (IsSeparated (p ≫ toricStructureMap K))
  let G := ULift.{u} CoverCharacter
  obtain ⟨s, c, n, U, _, hs, hp, hc, hcp, hU, hAff, _, hFrames, hDegree⟩ :=
    hBranchNormalization_exceptionalWallSimultaneousFrames K hξ hω
  let hA := isAffineOpen_finsetInf_of_separated f U hAff
  let M (g : G) := closedSubschemeIdealModule (s g).ker
  let E (g : G) (i : Fin n) : (M g).restrict (U i).ι ≅ structureModule (U i).toScheme :=
    Classical.choice (hFrames g i)
  let a (g : G) := -schemeLineFrameDerivedChernClass K f (M g) U hA hU
    (fun i => schemeLineFrameOfTrivialization (M g) (U i) (E g i))
  have hGround (g : G) : c g ≫ f = wallStructureMap K 0 := by
    change c g ≫ (p ≫ toricStructureMap K) = wallCurveInclusion K 0 ≫ toricStructureMap K
    rw [← Category.assoc, hcp g]
  let l (g : G) : moduleHOne (schemeRelativeCotangentSheaf K f) →ₗ[K] K := by
    letI : IsClosedImmersion (c g) := hc g
    letI := schemeModuleGroundLinear K (c g ≫ f)
    exact (wallDerivedCotangentTraceOfGround K 0 (c g ≫ f) (hGround g)).comp
      (affineCoverCotangentDerivedHOnePullback K f (c g) U hA hU)
  have hPair : ∀ g h : G, l g (a h) = if g = h then -2 else 0 := by
    intro g h
    letI : IsClosedImmersion (c g) := hc g
    letI := schemeModuleGroundLinear K (c g ≫ f)
    let V (i : Fin n) := c g ⁻¹ᵁ U i
    have hV : iSup V = ⊤ := by
      apply top_unique
      intro y _
      have hy : c g y ∈ iSup U := by rw [hU]; trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
    have hB (T : Finset (Fin n)) (hT : T.Nonempty) : IsAffineOpen (T.inf V) := by
      rw [← schemePreimage_cechInf (c g) U T]
      exact (hA T hT).preimage (c g)
    obtain ⟨D, hD⟩ := hDegree g h
    let Φ := affineCoverCotangentDerivedHOnePullback K f (c g) U hA hU
    let Ψ := wallDerivedCotangentTraceOfGround K 0 (c g ≫ f) (hGround g)
    let x := schemeLineFrameDerivedChernClass K f (M h) U hA hU
      (fun i => schemeLineFrameOfTrivialization (M h) (U i) (E h i))
    change Ψ (Φ (-x)) = if g = h then -2 else 0
    rw [map_neg, map_neg]
    have hx := schemeLineFrameDerivedChernClass_pullback K f (c g) U (M h) (E h) hA hB hU hV
    change Φ x = schemeLineFrameDerivedChernClass K (c g ≫ f)
      ((Scheme.Modules.pullback (c g)).obj (M h)) V hB hV
      (fun i => schemeLineFramePullback (c g) (M h) (U i) (E h i)) at hx
    rw [hx, wallDerivedCotangentTraceOfGround_chernClass K 0 _ (hGround g) _ V hB hV _ D]
    have hCast := congrArg (fun z : ℤ => (z : K)) hD
    by_cases eq : g = h
    · simpa only [eq, ite_true, Int.cast_neg, Int.cast_ofNat] using hCast
    · simpa only [eq, ite_false, Int.cast_neg, Int.cast_zero] using hCast
  exact ⟨s, c, n, U, hs, hp, hc, hcp, hU, hA, E, a, l, fun _ => rfl, hPair,
    linearIndependent_of_diagonal_functionals a l (fun _ => -2) (fun _ => by norm_num) hPair,
    fun g => ⟨hc g, hGround g, rfl⟩⟩

end

end Uniruledness.AbelianCover
