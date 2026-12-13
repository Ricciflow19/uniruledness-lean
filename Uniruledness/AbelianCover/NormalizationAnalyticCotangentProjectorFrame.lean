import Mathlib.LinearAlgebra.Dual.Lemmas
import Uniruledness.AbelianCover.FiniteFreeSpecialization
import Uniruledness.AbelianCover.HolomorphicCotangentProjectorInverse
import Uniruledness.AbelianCover.HolomorphicFiniteColumns
import Uniruledness.AbelianCover.NormalizationCotangentProjectorRank
import Uniruledness.AbelianCover.NormalizationRegularCotangentSpans

/-!
# The projected regular frame on an affine normalization open
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter KaehlerDifferential Opposite
  TopologicalSpace Uniruledness.AppendixA
open scoped Topology

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev X := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev T := V →L[ℂ] ℂ
private abbrev c (i : Z) := (normalizationComplexPoint_has_analyticChart i).choose.chart
private abbrev ground := toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricStructureMap ℂ
private abbrev R (U : X.Opens) := Γ(X, U)
local instance normalizationGround (U : X.Opens) : Algebra ℂ (R U) :=
  (schemeSectionsGroundHom ℂ ground U).hom.toAlgebra

/-- A finite free splitting of the regular cotangent module on the
affine normalization open, with rank-three projector. -/
structure NormalizationCotangentProjectorData (U : X.Opens) where
  m : ℕ
  inclusion : Ω[R U⁄ℂ] →ₗ[R U] (Fin m → R U)
  projection : (Fin m → R U) →ₗ[R U] Ω[R U⁄ℂ]
  split : projection.comp inclusion = LinearMap.id
  trace : LinearMap.trace (R U) (Fin m → R U) (inclusion.comp projection) = 3

namespace NormalizationCotangentProjectorData

variable {U : X.Opens} (D : NormalizationCotangentProjectorData U) (hU : IsAffineOpen U)

local notation "U₀" => normalizationComplexOpen U
private abbrev Coordinates := Fin D.m → ℂ

/-- The global regular differential defining a column of the frame. -/
def column (j : Fin D.m) : holomorphicCotangentSections c U₀ :=
  normalizationAffineCotangentSection hU (D.projection (Pi.single j 1))

/-- The chart frame evaluates a vector of coefficients in the columns. -/
def frame (i : Z) (x : V) : D.Coordinates →L[ℂ] T :=
  finiteColumnOperator (fun j => holomorphicCotangentCoordinates c U₀ (D.column hU j) i x)

private abbrev algProjector := D.inclusion.comp D.projection

/-- The same projector, evaluated in the scalar chart functions. -/
def projector (i : Z) (x : V) : D.Coordinates →L[ℂ] D.Coordinates :=
  finiteColumnOperator fun j k => holomorphicFunctionInChart c U₀
    (normalizationAffineFunctionSection hU (D.algProjector (Pi.single j 1) k)).val i x

private abbrev point (i : Z) (x : cotangentChartDomain c U₀ i) : U₀ :=
  ⟨(c i).symm x.val, x.property.2⟩

private abbrev eval (i : Z) (x : cotangentChartDomain c U₀ i) : R U →+* ℂ :=
  normalizationAffineOpenEvaluation hU (point i x).val (point i x).property

set_option maxHeartbeats 3700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem projector_eq_specialize (i : Z) (x : cotangentChartDomain c U₀ i) :
    (D.projector hU i x.val).toLinearMap = specializeFreeEnd (eval hU i x) D.algProjector := by
  apply LinearMap.ext
  intro v
  funext k
  change D.projector hU i x.val v k = _
  rw [projector, finiteColumnOperator_apply, specializeFreeEnd_apply]
  simp only [Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [holomorphicFunctionInChart_apply c _ i x.val x.property]
  exact mul_comm _ _

set_option maxHeartbeats 4100000 in
set_option backward.isDefEq.respectTransparency false in
private theorem frame_eval (i : Z) (x : cotangentChartDomain c U₀ i) (v : Fin D.m → R U) :
    D.frame hU i x.val (fun j => eval hU i x (v j)) =
      normalizationRegularCotangentEvaluation hU i x (D.projection v) := by
  let E := normalizationRegularCotangentEvaluation hU i x
  let u (j : Fin D.m) : Fin D.m → R U := Pi.single j 1
  have hv : ∑ j, v j • u j = v := by simp [u, ← Pi.single_smul, Finset.univ_sum_single]
  rw [frame, finiteColumnOperator_apply]
  calc
    _ = ∑ j, E (D.projection (v j • u j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [holomorphicCotangentCoordinates_apply c U₀ _ i x.val x.property, map_smul]
      exact (normalizationRegularCotangentEvaluation_smul hU i x (v j) (D.projection (u j))).symm
    _ = _ := by rw [← map_sum, ← map_sum, hv]

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The regular frame is surjective onto each analytic cotangent fiber. -/
theorem frame_surjective (i : Z) (x : cotangentChartDomain c U₀ i) :
    Function.Surjective (D.frame hU i x.val) := by
  intro η
  obtain ⟨α, hα⟩ := normalizationRegularCotangentEvaluation_surjective hU i x η
  refine ⟨fun j => eval hU i x (D.inclusion α j), ?_⟩
  rw [D.frame_eval hU i x]
  exact (congrArg (normalizationRegularCotangentEvaluation hU i x) (DFunLike.congr_fun D.split α)).trans hα

private theorem algProjector_idempotent :
    D.algProjector.comp D.algProjector = D.algProjector := by
  rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc D.projection D.inclusion D.projection,
    D.split, LinearMap.id_comp]

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
theorem projector_idempotent (i : Z) (x : cotangentChartDomain c U₀ i) :
    (D.projector hU i x.val).comp (D.projector hU i x.val) = D.projector hU i x.val := by
  apply ContinuousLinearMap.coe_injective
  change (D.projector hU i x.val).toLinearMap.comp (D.projector hU i x.val).toLinearMap = _
  rw [D.projector_eq_specialize hU i x, ← specializeFreeEnd_comp, D.algProjector_idempotent]

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
theorem projector_rank (i : Z) (x : cotangentChartDomain c U₀ i) :
    Module.finrank ℂ (D.projector hU i x.val).toLinearMap.range = Module.finrank ℂ T := by
  rw [D.projector_eq_specialize hU i x]
  have h := specializeFreeEnd_range_finrank (eval hU i x) D.algProjector
    D.algProjector_idempotent 3 (by simpa using D.trace)
  rw [h, ← LinearMap.toContinuousLinearMap.finrank_eq]
  change 3 = Module.finrank ℂ (Module.Dual ℂ V)
  simp [Subspace.dual_finrank_eq, Module.finrank_pi_fintype]

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The frame factors through the evaluated projector, including at
the branch points. -/
theorem frame_comp_projector (i : Z) (x : cotangentChartDomain c U₀ i) :
    (D.frame hU i x.val).comp (D.projector hU i x.val) = D.frame hU i x.val := by
  apply ContinuousLinearMap.coe_injective
  apply (Pi.basisFun ℂ (Fin D.m)).ext
  intro j
  let v : Fin D.m → R U := Pi.single j 1
  let v' (k : Fin D.m) := eval hU i x (v k)
  have hv' : (Pi.basisFun ℂ (Fin D.m)) j = v' := by
    rw [Pi.basisFun_apply]
    funext k
    by_cases hk : k = j <;> simp [v', v, Pi.single_apply, hk]
  rw [hv']
  change D.frame hU i x.val ((D.projector hU i x.val).toLinearMap v') = D.frame hU i x.val v'
  rw [D.projector_eq_specialize hU i x, specializeFreeEnd_eval, D.frame_eval hU i x, D.frame_eval hU i x]
  exact congrArg (normalizationRegularCotangentEvaluation hU i x)
    (DFunLike.congr_fun D.split (D.projection v))

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
theorem frame_analyticAt (i : Z) (x : cotangentChartDomain c U₀ i) :
    AnalyticAt ℂ (D.frame hU i) x.val := by
  apply analyticAt_finiteColumnOperator
  intro j
  exact normalizationAffineCotangentCoordinates_analyticAt hU i x.val x.property (D.projection (Pi.single j 1))

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
theorem projector_analyticAt (i : Z) (x : cotangentChartDomain c U₀ i) :
    AnalyticAt ℂ (D.projector hU i) x.val := by
  apply analyticAt_finiteColumnOperator
  intro j
  apply AnalyticAt.pi
  intro k
  exact normalizationAffineFunctionSection_inChart_analyticAt hU
    (D.algProjector (Pi.single j 1) k) i x.val x.property

/-- The unique right inverse in the image of the regular projector. -/
def inverse (i : Z) (x : V) : T →L[ℂ] D.Coordinates := by
  classical
  exact if hx : x ∈ cotangentChartDomain c U₀ i then
    Classical.choose (projector_existsUnique_rightInverse (D.projector hU i x) (D.frame hU i x)
      (D.projector_idempotent hU i ⟨x, hx⟩) (D.frame_comp_projector hU i ⟨x, hx⟩)
      (D.frame_surjective hU i ⟨x, hx⟩) (D.projector_rank hU i ⟨x, hx⟩)) else 0

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
theorem inverse_spec (i : Z) (x : cotangentChartDomain c U₀ i) :
    (D.frame hU i x.val).comp (D.inverse hU i x.val) = ContinuousLinearMap.id ℂ T ∧
      (D.projector hU i x.val).comp (D.inverse hU i x.val) = D.inverse hU i x.val := by
  rw [inverse, dite_eq_left x.property]
  exact (Classical.choose_spec (projector_existsUnique_rightInverse (D.projector hU i x.val)
    (D.frame hU i x.val) (D.projector_idempotent hU i x) (D.frame_comp_projector hU i x)
    (D.frame_surjective hU i x) (D.projector_rank hU i x))).1

set_option backward.isDefEq.respectTransparency false in
theorem inverse_analyticAt (i : Z) (x : cotangentChartDomain c U₀ i) :
    AnalyticAt ℂ (D.inverse hU i) x.val := by
  apply analyticAt_projector_rightInverse (D.frame_analyticAt hU i x) (D.projector_analyticAt hU i x)
  filter_upwards [(cotangentChartDomain_open c U₀ i).eventually_mem x.property] with y hy
  let z : cotangentChartDomain c U₀ i := ⟨y, hy⟩
  exact ⟨D.projector_idempotent hU i z, D.frame_comp_projector hU i z, D.frame_surjective hU i z,
    D.projector_rank hU i z, D.inverse_spec hU i z⟩

set_option maxHeartbeats 6800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse produces chart-independent holomorphic scalar
coefficients when applied to compatible cotangent covectors. -/
theorem inverse_chartChange (i j : Z) (x : cotangentChartDomain c U₀ i)
    (hj : (c i).symm x.val ∈ (c j).source) (η : T) :
    let y := c j ((c i).symm x.val)
    let t := (c i).symm.trans (c j)
    D.inverse hU i x.val (η.comp (fderiv ℂ t x.val)) = D.inverse hU j y η := by
  let y := c j ((c i).symm x.val)
  let t := (c i).symm.trans (c j)
  have hyq : (c j).symm y = (c i).symm x.val := (c j).left_inv hj
  have hy : y ∈ cotangentChartDomain c U₀ j := by
    refine ⟨(c j).map_source hj, ?_⟩
    change (c j).symm y ∈ U₀
    rw [hyq]
    exact x.property.2
  let z : cotangentChartDomain c U₀ j := ⟨y, hy⟩
  have hq : point j z = point i x := Subtype.ext hyq
  have hP : D.projector hU j y = D.projector hU i x.val := by
    apply ContinuousLinearMap.coe_injective
    rw [D.projector_eq_specialize hU j z, D.projector_eq_specialize hU i x]
    let ev (q : U₀) := normalizationAffineOpenEvaluation hU q.val q.property
    exact congrArg (fun q => specializeFreeEnd (ev q) D.algProjector) hq
  have hF (v : D.Coordinates) :
      D.frame hU i x.val v = (D.frame hU j y v).comp (fderiv ℂ t x.val) := by
    apply ContinuousLinearMap.ext
    intro u
    rw [frame, finiteColumnOperator_apply, frame, finiteColumnOperator_apply]
    simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply]
    apply Finset.sum_congr rfl
    intro k _
    have h := holomorphicCotangentCoordinates_chartChange c U₀
      (D.column hU k) i j x.val x.property hj
    exact congrArg (fun a : T => v k * a u) h
  let a := D.inverse hU i x.val (η.comp (fderiv ℂ t x.val))
  let b := D.inverse hU j y η
  let P := D.projector hU i x.val
  let A := D.frame hU i x.val
  have ha : P a = a := DFunLike.congr_fun (D.inverse_spec hU i x).2 _
  have hb : P b = b := by
    change D.projector hU i x.val b = b
    rw [← hP]
    exact DFunLike.congr_fun (D.inverse_spec hU j z).2 η
  let a' : P.toLinearMap.range := ⟨a, a, ha⟩
  let b' : P.toLinearMap.range := ⟨b, b, hb⟩
  have hA : A a = A b := by
    change A a = D.frame hU i x.val b
    rw [hF b]
    have hb₀ : D.frame hU j y b = η := DFunLike.congr_fun (D.inverse_spec hU j z).1 η
    rw [hb₀]
    exact DFunLike.congr_fun (D.inverse_spec hU i x).1 (η.comp (fderiv ℂ t x.val))
  have hi := (projector_range_restrict_bijective P A (D.frame_comp_projector hU i x)
    (D.frame_surjective hU i x) (D.projector_rank hU i x)).1
  exact congrArg Subtype.val (hi (a₁ := a') (a₂ := b') hA)

end NormalizationCotangentProjectorData

end

end Uniruledness.AbelianCover
