import Uniruledness.AbelianCover.CurvaturePairingExactChange
import Uniruledness.AbelianCover.ExactWedgeIntegral
import Uniruledness.AbelianCover.HolomorphicAtlasDeRhamTwo

/-!
# The integrated triple pairing on real degree-two chart classes
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap MeasureTheory MeasureTheory.Measure
open scoped BigOperators ContDiff Topology

noncomputable section

variable {M E I : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- An exact difference has a compatible covector primitive in the atlas charts. -/
theorem exactChartTwoForms_exists_covectorPrimitive
    {c : I → OpenPartialHomeomorph M E} {A : I → I → E → E →L[ℂ] E}
    {α β : closedChartTwoForms c A} (h : α - β ∈ exactChartTwoForms c A) :
    ∃ θ : I → E → E →L[ℝ] ℝ, (∀ i, ContDiffOn ℝ 1 (θ i) (c i).target) ∧
      (∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source,
        θ i x = (θ j (((c i).symm.trans (c j)) x)).comp ((A i j x).restrictScalars ℝ)) ∧
      ∀ i x, x ∈ (c i).target →
        α.val i x - β.val i x = extDeriv (fun y => ofSubsingleton ℝ E ℝ 0 (θ i y)) x := by
  obtain ⟨ψ, hψ⟩ := h
  let L := ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  let θ (i : I) (x : E) := L.symm (ψ.val i x)
  refine ⟨θ, ?_, ?_, ?_⟩
  · intro i
    exact L.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      ((smoothCompatibleChartForms_smooth ψ.property i).of_le (by simp))
  · intro i j x hx
    ext v
    have hPull := smoothCompatibleChartForms_pullback ψ.property i j x hx
    exact congrArg (fun a : E [⋀^Fin 1]→L[ℝ] ℝ => a (fun _ => v)) hPull
  · intro i x hx
    have hOne : (fun y => ofSubsingleton ℝ E ℝ 0 (θ i y)) = ψ.val i := by
      funext y
      exact L.apply_symm_apply (ψ.val i y)
    rw [hOne]
    exact hψ i x hx

section Integral

variable [CompactSpace M] [Fintype I] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] [HasContDiffBump E]
  {μ : Measure E} [IsAddHaarMeasure μ]

variable (b : Module.Basis (Fin 6) ℝ E) (c : I → OpenPartialHomeomorph M E)
  (A : I → I → E → E →L[ℂ] E) (p : I → M → ℝ)

/-- The integrated pairing of a closed two-form with the square of a
closed two-form, computed with the chosen chart weights. -/
def atlasCurvatureSquareIntegral (D η : closedChartTwoForms c A) : ℝ :=
  ∑ i, ∫ x in (c i).target, p i ((c i).symm x) *
    coordinateWedgeTwo (D.val i x) (coordinateTwoFormPower (η.val i x) 2) b ∂μ

variable (hpOne : ∀ x, ∑ i, p i x = 1) (hpSupp : ∀ i, tsupport (p i) ⊆ (c i).source)
  (hpSmooth : ∀ i j, ContDiffOn ℝ 1 (fun x => p j ((c i).symm x)) (c i).target)
  (hTrans : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, ContDiffAt ℂ 2 ((c i).symm.trans (c j)) x)
  (hDeriv : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, HasFDerivAt ((c i).symm.trans (c j)) (A i j x) x)

include hpOne hpSupp hpSmooth hTrans hDeriv in
private theorem atlasCurvatureSquareIntegral_eq_of_exact_right
    (D η ξ : closedChartTwoForms c A) (h : η - ξ ∈ exactChartTwoForms c A) :
    atlasCurvatureSquareIntegral (μ := μ) b c A p D η = atlasCurvatureSquareIntegral (μ := μ) b c A p D ξ := by
  obtain ⟨θ, hθ, hθForm, hExact⟩ := exactChartTwoForms_exists_covectorPrimitive h
  refine finiteHolomorphicAtlas_curvatureIntegral_eq_of_exact_difference (μ := μ) b c A p
    D.val η.val ξ.val θ hpOne hpSupp hpSmooth hTrans hDeriv ?_ ?_ ?_ hθ hθForm hExact
  · intro σ hσ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl | rfl
    · exact fun i => smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible D) i
    · exact fun i => smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) i
    · exact fun i => smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible ξ) i
  · intro σ hσ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl | rfl
    · exact closedChartTwoForms_closed D
    · exact closedChartTwoForms_closed η
    · exact closedChartTwoForms_closed ξ
  · intro σ hσ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl | rfl
    · exact smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible D)
    · exact smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible η)
    · exact smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible ξ)

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
include hpOne hpSupp hpSmooth hTrans hDeriv in
/-- Pairing with any smooth compatible closed test form is invariant
under an exact change in the degree-two representative. -/
theorem atlasClosedTwoForm_wedgeIntegral_eq_of_exact {n : ℕ} (basis : Module.Basis (Fin (n + 2)) ℝ E)
    (D C : closedChartTwoForms c A) (h : D - C ∈ exactChartTwoForms c A)
    (B : smoothCompatibleChartForms c A n)
    (hClosed : ∀ i x, x ∈ (c i).target → extDeriv (B.val i) x = 0) :
    (∑ i, ∫ x in (c i).target, p i ((c i).symm x) * coordinateWedgeTwo (D.val i x) (B.val i x) basis ∂μ) =
      ∑ i, ∫ x in (c i).target, p i ((c i).symm x) * coordinateWedgeTwo (C.val i x) (B.val i x) basis ∂μ := by
  obtain ⟨θ, hθ, hθForm, hExact⟩ := exactChartTwoForms_exists_covectorPrimitive h
  have hB (i : I) := smoothCompatibleChartForms_smooth B.property i
  have hZero := finiteHolomorphicAtlas_integral_exact_wedge_closed (μ := μ) basis c A p θ B.val hpOne hpSupp
    hpSmooth hθ (fun i => (hB i).of_le (by simp)) hClosed hTrans hDeriv hθForm
    (smoothCompatibleChartForms_pullback B.property)
  let f (D' : closedChartTwoForms c A) (i : I) (x : E) :=
    p i ((c i).symm x) * coordinateWedgeTwo (D'.val i x) (B.val i x) basis
  have hInt (D' : closedChartTwoForms c A) (i : I) : IntegrableOn (f D' i) (c i).target μ :=
    integrableOn_weightedChartDensity (c i) (p i) _ (hpSupp i) (hpSmooth i i).continuousOn
      (coordinateWedgeTwo_apply_continuousOn
        (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible D') i).continuousOn (hB i).continuousOn basis)
  change (∑ i, ∫ x in (c i).target, f D i x ∂μ) = ∑ i, ∫ x in (c i).target, f C i x ∂μ
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hZero]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_sub (hInt D i) (hInt C i)]
  apply setIntegral_congr_fun (c i).open_target.measurableSet
  intro x hx
  have hDiff : coordinateWedgeTwo (D.val i x) (B.val i x) - coordinateWedgeTwo (C.val i x) (B.val i x) =
      coordinateWedgeTwo (extDeriv (fun y => ofSubsingleton ℝ E ℝ 0 (θ i y)) x) (B.val i x) := by
    change coordinateWedgeTwoLinearLeft (B.val i x) (D.val i x) -
      coordinateWedgeTwoLinearLeft (B.val i x) (C.val i x) = _
    rw [← map_sub, hExact i x hx]
    rfl
  dsimp only [f]
  rw [← mul_sub, ← ContinuousAlternatingMap.sub_apply, hDiff]

include hpOne hpSupp hpSmooth hTrans hDeriv in
private theorem atlasCurvatureSquareIntegral_eq_of_exact_left
    (D C η : closedChartTwoForms c A) (h : D - C ∈ exactChartTwoForms c A) :
    atlasCurvatureSquareIntegral (μ := μ) b c A p D η = atlasCurvatureSquareIntegral (μ := μ) b c A p C η := by
  let B (i : I) (x : E) := coordinateTwoFormPower (η.val i x) 2
  have hB (i : I) := coordinateTwoFormPower_smooth_closed_of_closed (c i).open_target (η.val i)
    (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) i) (closedChartTwoForms_closed η i) 2
  have hBForm (i j : I) (x : E) (hx : x ∈ ((c i).symm.trans (c j)).source) :
      B i x = (B j (((c i).symm.trans (c j)) x)).compContinuousLinearMap ((A i j x).restrictScalars ℝ) := by
    unfold B
    rw [smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible η) i j x hx, coordinateTwoFormPower_pullback]
  let β : smoothCompatibleChartForms c A 4 := ⟨B, (fun i => (hB i).1), hBForm⟩
  exact atlasClosedTwoForm_wedgeIntegral_eq_of_exact (μ := μ) c A p hpOne hpSupp hpSmooth hTrans hDeriv b
    D C h β (fun i => (hB i).2)

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In complex dimension three the curvature pairing with a square
descends to both real de Rham classes. -/
def atlasDeRhamTwoCurvatureSquarePairing : AtlasDeRhamTwo c A → AtlasDeRhamTwo c A → ℝ := by
  intro d a
  refine Quotient.liftOn₂ d a (atlasCurvatureSquareIntegral (μ := μ) b c A p) ?_
  intro D η C ξ hDC hηξ
  have hLeft : D - C ∈ exactChartTwoForms c A :=
    (Submodule.quotientRel_def (R := ℝ) (exactChartTwoForms c A) (x := D) (y := C)).mp hDC
  have hRight : η - ξ ∈ exactChartTwoForms c A :=
    (Submodule.quotientRel_def (R := ℝ) (exactChartTwoForms c A) (x := η) (y := ξ)).mp hηξ
  exact (atlasCurvatureSquareIntegral_eq_of_exact_left (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv
    D C η hLeft).trans
      (atlasCurvatureSquareIntegral_eq_of_exact_right (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv C η ξ hRight)

include hpSupp hpSmooth in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem atlasCurvatureSquareIntegrand_integrable (D η : closedChartTwoForms c A) (i : I) :
    IntegrableOn (fun x => p i ((c i).symm x) *
      coordinateWedgeTwo (D.val i x) (coordinateTwoFormPower (η.val i x) 2) b) (c i).target μ := by
  have hB := coordinateTwoFormPower_smooth_closed_of_closed (c i).open_target (η.val i)
    (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) i) (closedChartTwoForms_closed η i) 2
  exact integrableOn_weightedChartDensity (c i) (p i) _ (hpSupp i) (hpSmooth i i).continuousOn
    (coordinateWedgeTwo_apply_continuousOn
      (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible D) i).continuousOn hB.1.continuousOn b)

include hpSupp hpSmooth in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem atlasCurvatureSquareIntegral_add_left (D C η : closedChartTwoForms c A) :
    atlasCurvatureSquareIntegral (μ := μ) b c A p (D + C) η =
      atlasCurvatureSquareIntegral (μ := μ) b c A p D η + atlasCurvatureSquareIntegral (μ := μ) b c A p C η := by
  let B (i : I) (x : E) := coordinateTwoFormPower (η.val i x) 2
  let f (D' : closedChartTwoForms c A) (i : I) (x : E) :=
    p i ((c i).symm x) * coordinateWedgeTwo (D'.val i x) (B i x) b
  have hInt (D' : closedChartTwoForms c A) (i : I) : IntegrableOn (f D' i) (c i).target μ :=
    atlasCurvatureSquareIntegrand_integrable (μ := μ) b c A p hpSupp hpSmooth D' η i
  change (∑ i, ∫ x in (c i).target, f (D + C) i x ∂μ) =
    (∑ i, ∫ x in (c i).target, f D i x ∂μ) + ∑ i, ∫ x in (c i).target, f C i x ∂μ
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_add (hInt D i) (hInt C i)]
  apply setIntegral_congr_fun (c i).open_target.measurableSet
  intro x _
  change p i ((c i).symm x) * coordinateWedgeTwoLinearLeft (B i x) (D.val i x + C.val i x) b =
    p i ((c i).symm x) * coordinateWedgeTwoLinearLeft (B i x) (D.val i x) b +
      p i ((c i).symm x) * coordinateWedgeTwoLinearLeft (B i x) (C.val i x) b
  rw [map_add, ContinuousAlternatingMap.add_apply, mul_add]

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem atlasCurvatureSquareIntegral_smul_left (r : ℝ) (D η : closedChartTwoForms c A) :
    atlasCurvatureSquareIntegral (μ := μ) b c A p (r • D) η =
      r * atlasCurvatureSquareIntegral (μ := μ) b c A p D η := by
  unfold atlasCurvatureSquareIntegral
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (c i).open_target.measurableSet
  intro x _
  let B := coordinateTwoFormPower (η.val i x) 2
  change p i ((c i).symm x) * coordinateWedgeTwoLinearLeft B (r • D.val i x) b =
    r * (p i ((c i).symm x) * coordinateWedgeTwoLinearLeft B (D.val i x) b)
  rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_left_comm]

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a fixed square class, the integrated curvature pairing is
linear in the first de Rham class. -/
def atlasDeRhamTwoCurvatureSquarePairingLinearLeft (a : AtlasDeRhamTwo c A) : AtlasDeRhamTwo c A →ₗ[ℝ] ℝ where
  toFun D := atlasDeRhamTwoCurvatureSquarePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv D a
  map_add' D C := by
    refine Quotient.inductionOn D fun d => Quotient.inductionOn C fun c' => Quotient.inductionOn a fun η => ?_
    exact atlasCurvatureSquareIntegral_add_left (μ := μ) b c A p hpSupp hpSmooth d c' η
  map_smul' r D := by
    refine Quotient.inductionOn D fun d => Quotient.inductionOn a fun η => ?_
    exact atlasCurvatureSquareIntegral_smul_left (μ := μ) b c A p r d η

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two classes with disjointly supported representatives have no
mixed term in the integrated curvature pairing with their square. -/
theorem atlasDeRhamTwoCurvatureSquarePairing_add_of_disjoint
    (D η ξ : closedChartTwoForms c A)
    (hDisjoint : ∀ i x, x ∈ (c i).target → η.val i x = 0 ∨ ξ.val i x = 0) :
    let F := atlasDeRhamTwoCurvatureSquarePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv
      (Submodule.Quotient.mk D)
    F (Submodule.Quotient.mk η + Submodule.Quotient.mk ξ) =
      F (Submodule.Quotient.mk η) + F (Submodule.Quotient.mk ξ) := by
  let f (α : closedChartTwoForms c A) (i : I) (x : E) :=
    p i ((c i).symm x) * coordinateWedgeTwo (D.val i x) (coordinateTwoFormPower (α.val i x) 2) b
  change (∑ i, ∫ x in (c i).target, f (η + ξ) i x ∂μ) =
    (∑ i, ∫ x in (c i).target, f η i x ∂μ) + ∑ i, ∫ x in (c i).target, f ξ i x ∂μ
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_add (atlasCurvatureSquareIntegrand_integrable (μ := μ) b c A p hpSupp hpSmooth D η i)
    (atlasCurvatureSquareIntegrand_integrable (μ := μ) b c A p hpSupp hpSmooth D ξ i)]
  apply setIntegral_congr_fun (c i).open_target.measurableSet
  intro x hx
  have hSquareZero : coordinateTwoFormPower (0 : E [⋀^Fin 2]→L[ℝ] ℝ) 2 = 0 :=
    map_zero (coordinateWedgeTwoLinearLeft (coordinateTwoFormPower (0 : E [⋀^Fin 2]→L[ℝ] ℝ) 1))
  have hZero : coordinateWedgeTwo (D.val i x) (coordinateTwoFormPower 0 2) = 0 := by
    rw [hSquareZero]
    exact map_zero (coordinateWedgeTwoLinearRight (D.val i x))
  have hZeroEval : (0 : E [⋀^Fin 6]→L[ℝ] ℝ) b = 0 := rfl
  change p i ((c i).symm x) *
      coordinateWedgeTwo (D.val i x) (coordinateTwoFormPower (η.val i x + ξ.val i x) 2) b =
    p i ((c i).symm x) * coordinateWedgeTwo (D.val i x) (coordinateTwoFormPower (η.val i x) 2) b +
      p i ((c i).symm x) * coordinateWedgeTwo (D.val i x) (coordinateTwoFormPower (ξ.val i x) 2) b
  rcases hDisjoint i x hx with h | h
  · simp only [h, zero_add, hZero, hZeroEval, mul_zero]
  · simp only [h, add_zero, hZero, hZeroEval, mul_zero]

end Integral

end

end Uniruledness.AbelianCover
