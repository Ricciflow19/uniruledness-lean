import Uniruledness.AbelianCover.AtlasDeRhamCurvaturePairing

/-!
# Pairing two real curvature classes on a compact complex surface
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap MeasureTheory MeasureTheory.Measure
open scoped BigOperators ContDiff Topology

noncomputable section

variable {M E I : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℝ E] [HasContDiffBump E]
  {c : I → OpenPartialHomeomorph M E} {A : I → I → E → E →L[ℂ] E}

private abbrev Form (n : ℕ) := E [⋀^Fin n]→L[ℝ] ℝ

/-- The first coordinate wedge power of a closed form, viewed as a compatible smooth form. -/
def closedChartTwoForm_firstPower (D : closedChartTwoForms c A) : smoothCompatibleChartForms c A 2 where
  val i x := coordinateTwoFormPower (D.val i x) 1
  property := ⟨fun i => (coordinateTwoFormPower_smooth_closed_of_closed (c i).open_target (D.val i)
      (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible D) i) (closedChartTwoForms_closed D i) 1).1,
    fun i j x hx => by
      let T := (c i).symm.trans (c j)
      change coordinateTwoFormPower (D.val i x) 1 =
        (coordinateTwoFormPower (D.val j (T x)) 1).compContinuousLinearMap ((A i j x).restrictScalars ℝ)
      rw [smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible D) i j x hx,
        coordinateTwoFormPower_pullback]⟩

/-- The mixed product of closed two-forms as a compatible smooth four-form. -/
def closedChartTwoForms_mixedWedge (D H : closedChartTwoForms c A) : smoothCompatibleChartForms c A 4 where
  val i x := coordinateWedgeTwo (D.val i x) (coordinateTwoFormPower (H.val i x) 1)
  property := by
    constructor
    · intro i
      have hH := coordinateTwoFormPower_smooth_closed_of_closed (c i).open_target (H.val i)
        (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible H) i) (closedChartTwoForms_closed H i) 1
      exact (coordinateWedgeTwo_smooth_closed_of_closed (c i).open_target (D.val i) _
        (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible D) i) (closedChartTwoForms_closed D i)
        hH.1 hH.2).1
    · intro i j x hx
      let T := (c i).symm.trans (c j)
      change coordinateWedgeTwo (D.val i x) (coordinateTwoFormPower (H.val i x) 1) =
        (coordinateWedgeTwo (D.val j (T x)) (coordinateTwoFormPower (H.val j (T x)) 1)).compContinuousLinearMap
          ((A i j x).restrictScalars ℝ)
      rw [smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible D) i j x hx,
        smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible H) i j x hx,
        coordinateTwoFormPower_pullback, coordinateWedgeTwo_pullback]

omit [FiniteDimensional ℝ E] in
/-- The compatible mixed product of closed two-forms is closed. -/
theorem closedChartTwoForms_mixedWedge_closed (D H : closedChartTwoForms c A) (i : I) (x : E)
    (hx : x ∈ (c i).target) : extDeriv ((closedChartTwoForms_mixedWedge D H).val i) x = 0 := by
  have hH := coordinateTwoFormPower_smooth_closed_of_closed (c i).open_target (H.val i)
    (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible H) i) (closedChartTwoForms_closed H i) 1
  exact (coordinateWedgeTwo_smooth_closed_of_closed (c i).open_target (D.val i) _
    (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible D) i) (closedChartTwoForms_closed D i)
    hH.1 hH.2).2 x hx

variable [CompactSpace M] [Fintype I] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsAddHaarMeasure μ]

variable (b : Module.Basis (Fin 4) ℝ E) (p : I → M → ℝ)

/-- Integrate the mixed product of two closed two-forms on a surface. -/
def atlasSurfaceCurvatureIntegral (D H : closedChartTwoForms c A) : ℝ :=
  ∑ i, ∫ x in (c i).target, p i ((c i).symm x) * (closedChartTwoForms_mixedWedge D H).val i x b ∂μ

omit [CompactSpace M] [FiniteDimensional ℂ E] [μ.IsAddHaarMeasure] in
/-- The mixed product integral is symmetric. -/
theorem atlasSurfaceCurvatureIntegral_symm (D H : closedChartTwoForms c A) :
    atlasSurfaceCurvatureIntegral (μ := μ) b p D H = atlasSurfaceCurvatureIntegral (μ := μ) b p H D := by
  unfold atlasSurfaceCurvatureIntegral
  apply Finset.sum_congr rfl
  intro i _
  apply setIntegral_congr_fun (c i).open_target.measurableSet
  intro x _
  change p i ((c i).symm x) * coordinateWedgeTwo (D.val i x) (coordinateTwoFormPower (H.val i x) 1) b =
    p i ((c i).symm x) * coordinateWedgeTwo (H.val i x) (coordinateTwoFormPower (D.val i x) 1) b
  exact congrArg (fun η : Form (E := E) 4 => p i ((c i).symm x) * η b)
    (coordinateWedgeTwo_swap b (D.val i x) (H.val i x) (constOfIsEmpty ℝ E (Fin 0) 1))

variable (hpOne : ∀ x, ∑ i, p i x = 1) (hpSupp : ∀ i, tsupport (p i) ⊆ (c i).source)
  (hpSmooth : ∀ i j, ContDiffOn ℝ 1 (fun x => p j ((c i).symm x)) (c i).target)
  (hTrans : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → ContDiffAt ℂ 2 ((c i).symm.trans (c j)) x)
  (hDeriv : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → HasFDerivAt ((c i).symm.trans (c j)) (A i j x) x)

include hpOne hpSupp hpSmooth hTrans hDeriv in
private theorem atlasSurfaceCurvatureIntegral_eq_of_exact_left (D D' H : closedChartTwoForms c A)
    (h : D - D' ∈ exactChartTwoForms c A) :
    atlasSurfaceCurvatureIntegral (μ := μ) b p D H = atlasSurfaceCurvatureIntegral (μ := μ) b p D' H :=
  atlasClosedTwoForm_wedgeIntegral_eq_of_exact (μ := μ) c A p hpOne hpSupp hpSmooth hTrans hDeriv b D D' h
    (closedChartTwoForm_firstPower H) (fun i x hx =>
      (coordinateTwoFormPower_smooth_closed_of_closed (c i).open_target (H.val i)
        (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible H) i) (closedChartTwoForms_closed H i) 1).2 x hx)

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The mixed pairing on the real curvature classes of a compact complex surface. -/
def atlasSurfaceCurvaturePairing (D H : AtlasDeRhamTwo c A) : ℝ :=
  Quotient.liftOn₂ D H (atlasSurfaceCurvatureIntegral (μ := μ) b p) fun d h d' h' hd hh => by
    have hD : d - d' ∈ exactChartTwoForms c A := (Submodule.quotientRel_def (R := ℝ) _ (x := d) (y := d')).mp hd
    have hH : h - h' ∈ exactChartTwoForms c A := (Submodule.quotientRel_def (R := ℝ) _ (x := h) (y := h')).mp hh
    calc
      atlasSurfaceCurvatureIntegral (μ := μ) b p d h = atlasSurfaceCurvatureIntegral (μ := μ) b p d' h :=
        atlasSurfaceCurvatureIntegral_eq_of_exact_left (μ := μ) b p hpOne hpSupp hpSmooth hTrans hDeriv d d' h hD
      _ = atlasSurfaceCurvatureIntegral (μ := μ) b p h d' := atlasSurfaceCurvatureIntegral_symm (μ := μ) b p d' h
      _ = atlasSurfaceCurvatureIntegral (μ := μ) b p h' d' :=
        atlasSurfaceCurvatureIntegral_eq_of_exact_left (μ := μ) b p hpOne hpSupp hpSmooth hTrans hDeriv h h' d' hH
      _ = atlasSurfaceCurvatureIntegral (μ := μ) b p d' h' := atlasSurfaceCurvatureIntegral_symm (μ := μ) b p h' d'

/-- Evaluate the surface pairing using closed representatives. -/
theorem atlasSurfaceCurvaturePairing_mk (D H : closedChartTwoForms c A) :
    atlasSurfaceCurvaturePairing (μ := μ) b p hpOne hpSupp hpSmooth hTrans hDeriv
      (Submodule.Quotient.mk D) (Submodule.Quotient.mk H) = atlasSurfaceCurvatureIntegral (μ := μ) b p D H := rfl

include hpSupp hpSmooth in
omit [FiniteDimensional ℝ E] [Fintype I] [FiniteDimensional ℂ E] in
private theorem atlasSurfaceCurvatureIntegral_integrable (D H : closedChartTwoForms c A) (i : I) :
    IntegrableOn (fun x => p i ((c i).symm x) * (closedChartTwoForms_mixedWedge D H).val i x b) (c i).target μ :=
  integrableOn_weightedChartDensity (c i) (p i) _ (hpSupp i) (hpSmooth i i).continuousOn
    ((continuous_eval_const (b : Fin 4 → E)).comp_continuousOn
      (smoothCompatibleChartForms_smooth (closedChartTwoForms_mixedWedge D H).property i).continuousOn)

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a fixed second class, the mixed surface pairing is real-linear. -/
def atlasSurfaceCurvaturePairingLinear (H : AtlasDeRhamTwo c A) : AtlasDeRhamTwo c A →ₗ[ℝ] ℝ where
  toFun D := atlasSurfaceCurvaturePairing (μ := μ) b p hpOne hpSupp hpSmooth hTrans hDeriv D H
  map_add' D D' := by
    refine Quotient.inductionOn H fun h => Quotient.inductionOn D fun d => Quotient.inductionOn D' fun d' => ?_
    change atlasSurfaceCurvatureIntegral (μ := μ) b p (d + d') h =
      atlasSurfaceCurvatureIntegral (μ := μ) b p d h + atlasSurfaceCurvatureIntegral (μ := μ) b p d' h
    unfold atlasSurfaceCurvatureIntegral
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hI := atlasSurfaceCurvatureIntegral_integrable (A := A) (μ := μ) b p hpSupp hpSmooth
    rw [← integral_add (hI d h i) (hI d' h i)]
    apply setIntegral_congr_fun (c i).open_target.measurableSet
    intro x _
    let P := coordinateWedgeTwoLinearLeft (coordinateTwoFormPower (h.val i x) 1)
    change p i ((c i).symm x) * P (d.val i x + d'.val i x) b = _
    rw [P.map_add, ContinuousAlternatingMap.add_apply, mul_add]
    rfl
  map_smul' t D := by
    refine Quotient.inductionOn H fun h => Quotient.inductionOn D fun d => ?_
    change atlasSurfaceCurvatureIntegral (μ := μ) b p (t • d) h =
      t * atlasSurfaceCurvatureIntegral (μ := μ) b p d h
    unfold atlasSurfaceCurvatureIntegral
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (c i).open_target.measurableSet
    intro x _
    let P := coordinateWedgeTwoLinearLeft (coordinateTwoFormPower (h.val i x) 1)
    change p i ((c i).symm x) * P (t • d.val i x) b = _
    rw [P.map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    change _ = t * (p i ((c i).symm x) * P (d.val i x) b)
    ac_rfl

/-- The surface pairing is invariant under exchange of the two classes. -/
theorem atlasSurfaceCurvaturePairing_comm (D H : AtlasDeRhamTwo c A) :
    atlasSurfaceCurvaturePairing (μ := μ) b p hpOne hpSupp hpSmooth hTrans hDeriv D H =
      atlasSurfaceCurvaturePairing (μ := μ) b p hpOne hpSupp hpSmooth hTrans hDeriv H D := by
  refine Quotient.inductionOn D fun d => Quotient.inductionOn H fun h => ?_
  exact atlasSurfaceCurvatureIntegral_symm (μ := μ) b p d h

end

end Uniruledness.AbelianCover
