import Uniruledness.AbelianCover.CoverCoordinateSplitting
import Uniruledness.AbelianCover.LiftedWallCotangentTraceBasePullback
import Uniruledness.AbelianCover.LiftedWallDerivedTraceComparison
import Uniruledness.AbelianCover.NormalizationInvariantDerivedPullback
import Uniruledness.AbelianCover.NormalizationCotangentDerivedHOne
import Uniruledness.AppendixA.ToricSeparated

/-!
# Wall traces separate the augmentation classes from base pullbacks
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance derivedWallCoordinateIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance derivedWallCoordinateHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

variable [CharZero (toricScheme K).functionField]

private abbrev Z := toricKummerCover K (hBranchRatio K)
private abbrev p := toricKummerCoverMap K (hBranchRatio K)
private abbrev f := toricStructureMap K
private abbrev g := p K ≫ f K
private abbrev S := moduleHOne (schemeRelativeCotangentSheaf K (f K))
private abbrev H := moduleHOne (schemeRelativeCotangentSheaf K (g K))

/-- Actual pullback from the first algebraic cotangent group of the toric base. -/
def normalizationDerivedBasePullback :
    letI := schemeModuleGroundLinear K (f K)
    letI := schemeModuleGroundLinear K (g K)
    S K →ₗ[K] H K := by
  letI := schemeModuleGroundLinear K (f K)
  letI := schemeModuleGroundLinear K (g K)
  letI : IsFinite (p K) := toricKummerCoverMap_isFinite K (hBranchRatio K)
  exact affineCoverCotangentDerivedHOnePullback K (f K) (p K) (toricCechChartOpen K)
    (toricCechIntersection_isAffine K) (toricCechChartOpen_iSup K)

variable {I : Type} [DecidableEq I] [Fintype I]
variable (U : I → (Z K).Opens)
variable (hA : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf U)) (hU : iSup U = ⊤)
variable (w : WallIndex) (c : wallCurve K w ⟶ Z K) [IsAffineHom c]
variable (hc : c ≫ p K = wallCurveInclusion K w)

/-- Pull back an algebraic cotangent class to the lifted wall and take its Laurent trace. -/
def normalizationDerivedLiftedWallPairing :
    letI := schemeModuleGroundLinear K (g K)
    H K →ₗ[K] K := by
  letI := schemeModuleGroundLinear K (g K)
  letI := schemeModuleGroundLinear K (c ≫ g K)
  exact (wallDerivedCotangentTraceOfGround K w (c ≫ g K) (liftedWall_ground_eq K w (p K) c hc)).comp
    (affineCoverCotangentDerivedHOnePullback K (g K) c U hA hU)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A lifted wall evaluates a pulled-back base class through the corresponding
ordinary Čech class, independently of the auxiliary cover on the normalization. -/
theorem normalizationDerivedLiftedWallPairing_base
    (x : ModulePresheafCechHOne (schemeCotangentPresheaf K (f K)) (toricCechChartOpen K)) :
    normalizationDerivedLiftedWallPairing K U hA hU w c hc
      (normalizationDerivedBasePullback K (toricBaseCotangentDerivedHOneEquiv K x)) =
      liftedWallCotangentCechTrace K (p K) w c hc
        (schemeCotangentCechHOnePullback (K := K) (p := p K) (U := toricCechChartOpen K) (f := f K) x) := by
  letI := schemeModuleGroundLinear K (f K)
  letI := schemeModuleGroundLinear K (g K)
  letI := schemeModuleGroundLinear K (c ≫ g K)
  letI : IsFinite (p K) := toricKummerCoverMap_isFinite K (hBranchRatio K)
  letI : IsSeparated (f K) := toricStructureMap_separated K
  letI : IsSeparated (g K) := inferInstanceAs (IsSeparated (p K ≫ f K))
  let V (i : MaximalChart) := p K ⁻¹ᵁ toricCechChartOpen K i
  have hV : iSup V = ⊤ := by
    apply top_unique
    intro y _
    have hy : p K y ∈ iSup (toricCechChartOpen K) := by rw [toricCechChartOpen_iSup K]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  have hB (T : Finset MaximalChart) (hT : T.Nonempty) : IsAffineOpen (T.inf V) := by
    rw [← schemePreimage_cechInf (p K) (toricCechChartOpen K) T]
    exact (toricCechIntersection_isAffine K T hT).preimage (p K)
  let E := toricBaseCotangentDerivedHOneEquiv K
  let F := normalizationCotangentDerivedHOneEquiv K
  let L := schemeCotangentCechHOnePullback (K := K) (p := p K) (U := toricCechChartOpen K) (f := f K)
  let P := affineCoverCotangentDerivedHOnePullback K (g K) c U hA hU
  let Q := affineCoverCotangentDerivedHOnePullback K (g K) c V hB hV
  let t := wallDerivedCotangentTraceOfGround K w (c ≫ g K) (liftedWall_ground_eq K w (p K) c hc)
  have hPQ : P = Q := affineCoverCotangentDerivedHOnePullback_eq_of_covers K (g K) c U V hA hB hU hV
  change t (P (F (L (E.symm (E x))))) = _
  rw [E.symm_apply_apply, hPQ]
  exact liftedWallDerivedCotangentTrace_compare K (p K) w c hc hB hV (L x)

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exceptional augmentation vectors supplement the base classes when
their actual wall traces give the diagonal matrix with entries (-2). -/
noncomputable def normalizationDerivedWallCoordinateEquiv {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (c : CoverCharacter → (wallCurve K 0 ⟶ Z K))
    (hc : ∀ i, c i ≫ p K = wallCurveInclusion K 0)
    (hImm : ∀ i, IsClosedImmersion (c i))
    (classes : CoverCharacter → H K)
    (hPair : ∀ i j, letI := hImm i
      normalizationDerivedLiftedWallPairing K U hA hU 0 (c i) (hc i) (classes j) =
        if j = i then -2 else 0) :
    letI := schemeModuleGroundLinear K (f K)
    letI := schemeModuleGroundLinear K (g K)
    (S K × characterAugmentation K) ≃ₗ[K] H K := by
  letI := schemeModuleGroundLinear K (f K)
  letI := schemeModuleGroundLinear K (g K)
  let l (i : CoverCharacter) : H K →ₗ[K] K := by
    letI := hImm i
    exact normalizationDerivedLiftedWallPairing K U hA hU 0 (c i) (hc i)
  have hConst (v : S K) (i j : CoverCharacter) :
      l i (normalizationDerivedBasePullback K v) = l j (normalizationDerivedBasePullback K v) := by
    letI := hImm i
    letI := hImm j
    obtain ⟨x, rfl⟩ := (toricBaseCotangentDerivedHOneEquiv K).surjective v
    calc
      _ = _ := normalizationDerivedLiftedWallPairing_base K U hA hU 0 (c i) (hc i) x
      _ = _ := liftedWallCotangentCechTrace_baseIndependent K (p K) 0 (c i) (c j) (hc i) (hc j) x
      _ = _ := (normalizationDerivedLiftedWallPairing_base K U hA hU 0 (c j) (hc j) x).symm
  have hS := toricBaseCotangentDerivedHOne_finrank K hξ
  have hH := normalizationCotangentDerivedHOne_finrank K hξ
  letI : FiniteDimensional K (S K) := FiniteDimensional.of_finrank_pos (hS.symm ▸ (by decide : 0 < 3))
  letI : FiniteDimensional K (H K) := FiniteDimensional.of_finrank_pos (hH.symm ▸ (by decide : 0 < 29))
  exact coverCoordinateEquiv_of_constant_wall_pairings (normalizationDerivedBasePullback K) classes l
    (normalizationCotangentDerivedHOnePullback_injective K hξ) hConst hPair hS hH

end

end Uniruledness.AbelianCover
