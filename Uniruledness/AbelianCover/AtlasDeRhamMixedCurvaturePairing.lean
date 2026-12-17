import Uniruledness.AbelianCover.AtlasDeRhamCurvaturePairing

/-!
# The mixed wedge pairing on real degree-two de Rham classes
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap MeasureTheory MeasureTheory.Measure
open scoped BigOperators ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev Form (n : ℕ) := E [⋀^Fin n]→L[ℝ] ℝ

private def mixedTwoFormSquare (η ξ : Form (E := E) 2) : Form (E := E) 4 :=
  coordinateWedgeTwo η (coordinateTwoFormPower ξ 1)

private theorem mixedTwoFormSquare_self (η : Form (E := E) 2) :
    mixedTwoFormSquare η η = coordinateTwoFormPower η 2 := rfl

private theorem mixedTwoFormSquare_symm (b : Module.Basis (Fin 6) ℝ E) (η ξ : Form (E := E) 2) :
    mixedTwoFormSquare η ξ = mixedTwoFormSquare ξ η :=
  coordinateWedgeTwo_swap b η ξ _

private theorem coordinateTwoFormPower_add_sq (b : Module.Basis (Fin 6) ℝ E) (η ξ : Form (E := E) 2) :
    coordinateTwoFormPower (η + ξ) 2 =
      coordinateTwoFormPower η 2 + coordinateTwoFormPower ξ 2 + 2 • mixedTwoFormSquare η ξ := by
  let U := constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)
  change coordinateWedgeTwoLinearLeft (coordinateWedgeTwoLinearLeft U (η + ξ)) (η + ξ) =
    coordinateWedgeTwo η (coordinateWedgeTwo η U) + coordinateWedgeTwo ξ (coordinateWedgeTwo ξ U) +
      2 • mixedTwoFormSquare η ξ
  rw [map_add, map_add]
  change coordinateWedgeTwoLinearRight η (coordinateWedgeTwo η U + coordinateWedgeTwo ξ U) +
    coordinateWedgeTwoLinearRight ξ (coordinateWedgeTwo η U + coordinateWedgeTwo ξ U) = _
  rw [map_add, map_add]
  change coordinateTwoFormPower η 2 + mixedTwoFormSquare η ξ +
    (mixedTwoFormSquare ξ η + coordinateTwoFormPower ξ 2) = _
  rw [mixedTwoFormSquare_symm b ξ η, two_nsmul]
  change _ = coordinateTwoFormPower η 2 + coordinateTwoFormPower ξ 2 + _
  abel

variable {M I : Type*} [TopologicalSpace M] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [CompactSpace M] [Fintype I] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  [HasContDiffBump E] {μ : Measure E} [IsAddHaarMeasure μ]

variable (b : Module.Basis (Fin 6) ℝ E) (c : I → OpenPartialHomeomorph M E)
  (A : I → I → E → E →L[ℂ] E) (p : I → M → ℝ)

private def mixedDensity (D η ξ : closedChartTwoForms c A) (i : I) (x : E) : ℝ :=
  p i ((c i).symm x) * coordinateWedgeTwo (D.val i x)
    (mixedTwoFormSquare (η.val i x) (ξ.val i x)) b

/-- The mixed wedge integral in the chosen finite atlas. -/
def atlasMixedCurvatureIntegral (D η ξ : closedChartTwoForms c A) : ℝ :=
  ∑ i, ∫ x in (c i).target, mixedDensity b c A p D η ξ i x ∂μ

variable (hpOne : ∀ x, ∑ i, p i x = 1) (hpSupp : ∀ i, tsupport (p i) ⊆ (c i).source)
  (hpSmooth : ∀ i j, ContDiffOn ℝ 1 (fun x => p j ((c i).symm x)) (c i).target)
  (hTrans : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, ContDiffAt ℂ 2 ((c i).symm.trans (c j)) x)
  (hDeriv : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, HasFDerivAt ((c i).symm.trans (c j)) (A i j x) x)

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
include hpSupp hpSmooth in
private theorem mixedDensity_integrable (D η ξ : closedChartTwoForms c A) (i : I) :
    IntegrableOn (mixedDensity b c A p D η ξ i) (c i).target μ := by
  let U (α : closedChartTwoForms c A) (x : E) := coordinateTwoFormPower (α.val i x) 2
  let f (α : closedChartTwoForms c A) (x : E) :=
    p i ((c i).symm x) * coordinateWedgeTwo (D.val i x) (U α x) b
  have hWeighted (α : closedChartTwoForms c A) : IntegrableOn (f α) (c i).target μ := by
    have hU := coordinateTwoFormPower_smooth_closed_of_closed (c i).open_target (α.val i)
      (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible α) i)
      (closedChartTwoForms_closed α i) 2
    exact integrableOn_weightedChartDensity (c i) (p i) _ (hpSupp i) (hpSmooth i i).continuousOn
      (coordinateWedgeTwo_apply_continuousOn
        (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible D) i).continuousOn
        hU.1.continuousOn b)
  have hEq (x : E) : f (η + ξ) x = f η x + f ξ x + 2 * mixedDensity b c A p D η ξ i x := by
    have h := coordinateTwoFormPower_add_sq b (η.val i x) (ξ.val i x)
    change U (η + ξ) x = U η x + U ξ x + 2 • mixedTwoFormSquare (η.val i x) (ξ.val i x) at h
    change p i ((c i).symm x) * coordinateWedgeTwoLinearRight (D.val i x) (U (η + ξ) x) b = _
    rw [h, map_add, map_add, map_nsmul, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.add_apply, two_nsmul, ContinuousAlternatingMap.add_apply]
    simp only [f, mixedDensity, coordinateWedgeTwoLinearRight, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have hF : mixedDensity b c A p D η ξ i =
      fun x => (1 / 2 : ℝ) * (f (η + ξ) x - f η x - f ξ x) := by
    funext x
    linarith [hEq x]
  rw [hF]
  exact (((hWeighted (η + ξ)).sub (hWeighted η)).sub (hWeighted ξ)).const_mul _

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
include hpSupp hpSmooth in
private theorem mixedIntegral_polarization (D η ξ : closedChartTwoForms c A) :
    atlasCurvatureSquareIntegral (μ := μ) b c A p D (η + ξ) =
      atlasCurvatureSquareIntegral (μ := μ) b c A p D η +
      atlasCurvatureSquareIntegral (μ := μ) b c A p D ξ + 2 * atlasMixedCurvatureIntegral (μ := μ) b c A p D η ξ := by
  let f (α β : closedChartTwoForms c A) (i : I) := mixedDensity b c A p D α β i
  change (∑ i, ∫ x in (c i).target, f (η + ξ) (η + ξ) i x ∂μ) =
      (∑ i, ∫ x in (c i).target, f η η i x ∂μ) +
      (∑ i, ∫ x in (c i).target, f ξ ξ i x ∂μ) + 2 * ∑ i, ∫ x in (c i).target, f η ξ i x ∂μ
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hInt (α β : closedChartTwoForms c A) : IntegrableOn (f α β i) (c i).target μ :=
    mixedDensity_integrable (μ := μ) b c A p hpSupp hpSmooth D α β i
  rw [← integral_const_mul, ← integral_add (hInt η η) (hInt ξ ξ)]
  change _ = (∫ x in (c i).target, (f η η i + f ξ ξ i) x ∂μ) +
    ∫ x in (c i).target, 2 * f η ξ i x ∂μ
  rw [← integral_add ((hInt η η).add (hInt ξ ξ)) ((hInt η ξ).const_mul 2)]
  apply setIntegral_congr_fun (c i).open_target.measurableSet
  intro x _
  change p i ((c i).symm x) * coordinateWedgeTwoLinearRight (D.val i x)
    (coordinateTwoFormPower (η.val i x + ξ.val i x) 2) b = _
  rw [coordinateTwoFormPower_add_sq b, map_add, map_add, map_nsmul, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.add_apply, two_nsmul, ContinuousAlternatingMap.add_apply]
  simp only [f, mixedDensity, coordinateWedgeTwoLinearRight, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, mixedTwoFormSquare_self]
  ring

/-- The mixed (D\wedge\eta\wedge\xi) pairing, obtained by polarization
so it descends to all three de Rham classes. -/
def atlasDeRhamTwoMixedCurvaturePairing (D η ξ : AtlasDeRhamTwo c A) : ℝ :=
  let Q := atlasDeRhamTwoCurvatureSquarePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv D
  (Q (η + ξ) - Q η - Q ξ) / 2

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Computing the mixed pairing with representatives integrates their triple wedge. -/
theorem atlasDeRhamTwoMixedCurvaturePairing_mk (D η ξ : closedChartTwoForms c A) :
    atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv
      (Submodule.Quotient.mk D) (Submodule.Quotient.mk η) (Submodule.Quotient.mk ξ) =
        atlasMixedCurvatureIntegral (μ := μ) b c A p D η ξ := by
  change (atlasCurvatureSquareIntegral (μ := μ) b c A p D (η + ξ) -
    atlasCurvatureSquareIntegral (μ := μ) b c A p D η -
    atlasCurvatureSquareIntegral (μ := μ) b c A p D ξ) / 2 = _
  rw [mixedIntegral_polarization (μ := μ) b c A p hpSupp hpSmooth]
  ring

/-- The mixed pairing is symmetric in the two variable classes. -/
theorem atlasDeRhamTwoMixedCurvaturePairing_symm (D η ξ : AtlasDeRhamTwo c A) :
    atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv D η ξ =
      atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv D ξ η := by
  unfold atlasDeRhamTwoMixedCurvaturePairing
  rw [add_comm η ξ]
  ring

/-- Additivity of the square pairing on two classes is equivalent to
vanishing of their mixed term. -/
theorem atlasDeRhamTwoMixedCurvaturePairing_eq_zero_iff (D η ξ : AtlasDeRhamTwo c A) :
    let Q := atlasDeRhamTwoCurvatureSquarePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv D
    atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv D η ξ = 0 ↔
      Q (η + ξ) = Q η + Q ξ := by
  unfold atlasDeRhamTwoMixedCurvaturePairing
  constructor <;> intro h <;> linarith

/-- Setting the two variable classes equal recovers the square pairing. -/
theorem atlasDeRhamTwoMixedCurvaturePairing_self (D η : AtlasDeRhamTwo c A) :
    atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv D η η =
      atlasDeRhamTwoCurvatureSquarePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv D η := by
  refine Quotient.inductionOn D fun d => Quotient.inductionOn η fun a => ?_
  exact atlasDeRhamTwoMixedCurvaturePairing_mk (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv d a a

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- For fixed outer classes the mixed pairing is linear in the middle class. -/
def atlasDeRhamTwoMixedCurvaturePairingLinear
    (D ξ : AtlasDeRhamTwo c A) : AtlasDeRhamTwo c A →ₗ[ℝ] ℝ where
  toFun η := atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv D η ξ
  map_add' η θ := by
    refine Quotient.inductionOn D fun d => Quotient.inductionOn ξ fun h =>
      Quotient.inductionOn η fun a => Quotient.inductionOn θ fun e => ?_
    change atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv
      (Submodule.Quotient.mk d) (Submodule.Quotient.mk (a + e)) (Submodule.Quotient.mk h) = _
    let hMk := atlasDeRhamTwoMixedCurvaturePairing_mk (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv
    rw [hMk d (a + e) h]
    change _ = atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv
      (Submodule.Quotient.mk d) (Submodule.Quotient.mk a) (Submodule.Quotient.mk h) +
      atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv
        (Submodule.Quotient.mk d) (Submodule.Quotient.mk e) (Submodule.Quotient.mk h)
    rw [hMk d a h, hMk d e h]
    unfold atlasMixedCurvatureIntegral
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_add (mixedDensity_integrable (μ := μ) b c A p hpSupp hpSmooth d a h i)
      (mixedDensity_integrable (μ := μ) b c A p hpSupp hpSmooth d e h i)]
    apply setIntegral_congr_fun (c i).open_target.measurableSet
    intro x _
    let H := coordinateTwoFormPower (h.val i x) 1
    change p i ((c i).symm x) * coordinateWedgeTwoLinearRight (d.val i x)
      (coordinateWedgeTwoLinearLeft H (a.val i x + e.val i x)) b = _
    rw [map_add, map_add, ContinuousAlternatingMap.add_apply, mul_add]
    rfl
  map_smul' r η := by
    refine Quotient.inductionOn D fun d => Quotient.inductionOn ξ fun h =>
      Quotient.inductionOn η fun a => ?_
    change atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv
      (Submodule.Quotient.mk d) (Submodule.Quotient.mk (r • a)) (Submodule.Quotient.mk h) = _
    let hMk := atlasDeRhamTwoMixedCurvaturePairing_mk (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv
    rw [hMk d (r • a) h]
    change _ = r • atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv
      (Submodule.Quotient.mk d) (Submodule.Quotient.mk a) (Submodule.Quotient.mk h)
    rw [hMk d a h]
    unfold atlasMixedCurvatureIntegral
    rw [smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (c i).open_target.measurableSet
    intro x _
    let H := coordinateTwoFormPower (h.val i x) 1
    change p i ((c i).symm x) * coordinateWedgeTwoLinearRight (d.val i x)
      (coordinateWedgeTwoLinearLeft H (r • a.val i x)) b = _
    rw [map_smul, map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_left_comm]
    rfl

set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A finite sum of classes with vanishing pairwise mixed terms contributes
only diagonal terms and its pairing with the background class. -/
theorem atlasDeRhamTwoCurvatureSquarePairing_add_weighted_disjoint {G : Type*} [Fintype G]
    (D β : AtlasDeRhamTwo c A) (η : G → AtlasDeRhamTwo c A) (u : G → ℝ)
    (hOrth : ∀ g h, g ≠ h →
      atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv D (η g) (η h) = 0) :
    let Q := atlasDeRhamTwoCurvatureSquarePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv D
    let T := atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv D
    Q (β + ∑ g, u g • η g) = Q β + 2 * (∑ g, u g * T (η g) β) + ∑ g, u g ^ 2 * Q (η g) := by
  classical
  let Q := atlasDeRhamTwoCurvatureSquarePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv D
  let T := atlasDeRhamTwoMixedCurvaturePairing (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv D
  let L (a : AtlasDeRhamTwo c A) :=
    atlasDeRhamTwoMixedCurvaturePairingLinear (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv D a
  let S := ∑ g, u g • η g
  have hAdd (a d e : AtlasDeRhamTwo c A) : T (a + d) e = T a e + T d e :=
    (L e).map_add a d
  have hSymm (a d : AtlasDeRhamTwo c A) : T a d = T d a :=
    atlasDeRhamTwoMixedCurvaturePairing_symm (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv D a d
  have hSelf (a : AtlasDeRhamTwo c A) : T a a = Q a :=
    atlasDeRhamTwoMixedCurvaturePairing_self (μ := μ) b c A p hpOne hpSupp hpSmooth hTrans hDeriv D a
  have hSum (a : AtlasDeRhamTwo c A) : T S a = ∑ g, u g * T (η g) a := by
    change (L a) (∑ g, u g • η g) = _
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    exact LinearMap.map_smul (L a) (u g) (η g)
  have hDiag (g : G) : T S (η g) = u g * Q (η g) := by
    rw [hSum, ← hSelf (η g)]
    exact Finset.sum_eq_single g (fun h _ hg => (mul_eq_zero.mpr (Or.inr (hOrth h g hg)))) (by simp)
  have hSS : T S S = ∑ g, u g ^ 2 * Q (η g) := by
    rw [hSum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hSymm (η g) S, hDiag, pow_two, mul_assoc]
  change Q (β + S) = Q β + 2 * (∑ g, u g * T (η g) β) + ∑ g, u g ^ 2 * Q (η g)
  rw [← hSelf (β + S), hAdd, hSymm β (β + S), hSymm S (β + S), hAdd, hAdd,
    hSelf β, hSymm β S, hSS, hSum β]
  ring

end

end Uniruledness.AbelianCover
