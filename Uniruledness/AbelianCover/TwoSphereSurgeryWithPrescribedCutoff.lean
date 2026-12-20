import Uniruledness.AbelianCover.FramedSurgeryCompactGluing
import Uniruledness.AbelianCover.OpenOverlapDiffeomorphism
import Uniruledness.AbelianCover.RealLinearManifoldModel

/-! Two-sphere surgery can use a prescribed continuous radial cutoff
and the same Euclidean model on the exterior and the cap. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev Core := sphere (0 : Euc 3) 1
private abbrev Belt := sphere (0 : Euc 4) 1

/-- The open cap used for two-sphere surgery in dimension six. -/
abbrev twoSphereSurgeryCap (b : ℝ) : Opens (Euc 3 × Belt) :=
  ⟨{z | ‖z.1‖ < b}, isOpen_lt continuous_fst.norm continuous_const⟩

/-- Linear model coordinates for the cap of a framed two-sphere surgery. -/
def twoSphereSurgeryCapModelCoordinates : (Euc 3 × Euc 3) ≃L[ℝ] Euc 6 :=
  ContinuousLinearEquiv.ofFinrankEq (by
    change finrank ℝ (Euc 3 × Euc 3) = finrank ℝ (Euc 6)
    simp [finrank_prod])

local instance twoSphereSurgeryCoreDimension : Fact (finrank ℝ (Euc 3) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
local instance twoSphereSurgeryBeltDimension : Fact (finrank ℝ (Euc 4) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Use Euclidean coordinates for the smooth cap atlas. -/
@[instance_reducible]
def twoSphereSurgeryCapEuclideanChartedSpace (b : ℝ) :
    ChartedSpace (Euc 6) (twoSphereSurgeryCap b) :=
  let K := twoSphereSurgeryCap b
  let : ChartedSpace (Euc 3 × Euc 3) K :=
    inferInstanceAs (ChartedSpace (ModelProd (Euc 3) (Euc 3)) K)
  realLinearChartedSpace (twoSphereSurgeryCapModelCoordinates)

/-- The global Euclidean model on the cap describes its native
product smooth structure. -/
theorem twoSphereSurgeryCap_isManifold (b : ℝ) :
    letI := twoSphereSurgeryCapEuclideanChartedSpace b
    IsManifold (J (Euc 6)) ∞ (twoSphereSurgeryCap b) := by
  let K := twoSphereSurgeryCap b
  let : ChartedSpace (Euc 3 × Euc 3) K := inferInstanceAs (ChartedSpace (ModelProd (Euc 3) (Euc 3)) K)
  have hN : IsManifold ((J (Euc 3)).prod (𝓡 3)) ∞ K := by infer_instance
  let : IsManifold (J (Euc 3 × Euc 3)) ∞ K := by
    rw [show J (Euc 3 × Euc 3) = (J (Euc 3)).prod (𝓡 3) from modelWithCornersSelf_prod]
    exact hN
  exact realLinearChartedSpace_isManifold (twoSphereSurgeryCapModelCoordinates)

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (Euc 6) M] [IsManifold (J (Euc 6)) ∞ M]

set_option maxHeartbeats 7500000 in
/-- Framed two-sphere surgery at the specified cutoff, with the exact
overlap formula and the retained piece inclusion smooth. -/
theorem exists_framedTwoSphereSurgery_of_prescribed_cutoff
    (T : OpenPartialHomeomorph (Core × Euc 4) M) {R : ℝ}
    (hSrc : T.source = univ ×ˢ ball (0 : Euc 4) R)
    (hSmooth : ContMDiffOn ((𝓡 2).prod (J (Euc 4))) (J (Euc 6)) ∞ T T.source)
    (hInv : ContMDiffOn (J (Euc 6)) ((𝓡 2).prod (J (Euc 4))) ∞ T.symm T.target)
    (p₀ : Core) (q₀ : Belt)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < R)
    (ρ : M → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (T (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = T '' (univ ×ˢ ball (0 : Euc 4) b)) :
    let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
    let K := twoSphereSurgeryCap b
    letI := twoSphereSurgeryCapEuclideanChartedSpace b
    letI := twoSphereSurgeryCap_isManifold b
    ∃ e : OpenPartialHomeomorph U K,
      e.source = {x | ρ x.val < b} ∧ e.target = {y | a < ‖y.val.1‖} ∧
      (∀ x ∈ e.source, let z := T.symm x.val;
        (e x).val.1 = ρ x.val • z.1.val ∧ (e x).val.2.val = (ρ x.val)⁻¹ • z.2) ∧
      (∀ x ∈ e.source, ρ x.val = ‖(e x).val.1‖) ∧
      (∀ x ∈ e.source, ∃ r : ℝ, ∃ p : Core, ∃ q : Belt,
        r ∈ Ioo a b ∧ x.val = T (p, r • q.val) ∧ (e x).val = (r • p.val, q)) ∧
      ∃ (he : ContMDiffOn (J (Euc 6)) (J (Euc 6)) ∞ e e.source)
        (hei : ContMDiffOn (J (Euc 6)) (J (Euc 6)) ∞ e.symm e.target),
        letI := openOverlapChartedSpace (E := Euc 6) e
        letI := openOverlapGlue_isManifold e he hei
        CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
        IsLocalDiffeomorph (J (Euc 6)) (J (Euc 6)) ∞ (openOverlapGlueInl e) := by
  let K := twoSphereSurgeryCap b
  let I := J (Euc 6)
  let : ChartedSpace (Euc 3 × Euc 3) K := inferInstanceAs (ChartedSpace (ModelProd (Euc 3) (Euc 3)) K)
  let := twoSphereSurgeryCapEuclideanChartedSpace b
  let : IsManifold I ∞ K := twoSphereSurgeryCap_isManifold b
  have hN : IsManifold ((J (Euc 3)).prod (𝓡 3)) ∞ K := by infer_instance
  let : IsManifold (J (Euc 3 × Euc 3)) ∞ K := by
    rw [show J (Euc 3 × Euc 3) = (J (Euc 3)).prod (𝓡 3) from modelWithCornersSelf_prod]
    exact hN
  obtain ⟨e, _, hES, hET, hOverlap, hSwap, hPolar, he, hei, hC, hT, _⟩ :=
    exists_framedSurgery_compactHausdorff_of_cutoff I (m := 2) (n := 3) p₀ q₀ T
      hSmooth hInv ha (show a < (a + b) / 2 by linarith)
      (show (a + b) / 2 < b by linarith) hb hSrc ρ hρ hRadius hBelow
  let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
  change OpenPartialHomeomorph U K at e
  have hTo : ContMDiff (J (Euc 3 × Euc 3)) I ∞ (id : K → K) :=
    contMDiff_id_to_realLinearChartedSpace (twoSphereSurgeryCapModelCoordinates)
  have hFrom : ContMDiff I (J (Euc 3 × Euc 3)) ∞ (id : K → K) :=
    contMDiff_id_from_realLinearChartedSpace (twoSphereSurgeryCapModelCoordinates)
  have hG : ContMDiffOn I (J (Euc 3 × Euc 3)) ∞ e e.source := by
    rw [show J (Euc 3 × Euc 3) = (J (Euc 3)).prod (𝓡 3) from modelWithCornersSelf_prod]
    exact he
  have hGi : ContMDiffOn (J (Euc 3 × Euc 3)) I ∞ e.symm e.target := by
    rw [show J (Euc 3 × Euc 3) = (J (Euc 3)).prod (𝓡 3) from modelWithCornersSelf_prod]
    exact hei
  have hE : ContMDiffOn I I ∞ e e.source := hTo.comp_contMDiffOn hG
  have hEi : ContMDiffOn I I ∞ e.symm e.target := hGi.comp hFrom.contMDiffOn (fun _ h => h)
  have hAnn (x : U) (hx : x ∈ e.source) :
      ∃ r : ℝ, ∃ p : Core, ∃ q : Belt,
        r ∈ Ioo a b ∧ x.val = T (p, r • q.val) ∧ (e x).val = (r • p.val, q) := by
    obtain ⟨t, p, q, ht, hX, hY⟩ := hPolar x hx
    exact ⟨Real.exp t, p, q,
      ⟨(Real.log_lt_iff_lt_exp ha).mp ht.1, (Real.lt_log_iff_exp_lt (ha.trans hab)).mp ht.2⟩, hX, hY⟩
  exact ⟨e, hES, hET, hSwap, hOverlap, hAnn, hE, hEi, hC, hT,
    (openOverlapGlue_isLocalDiffeomorph_inclusions e hE hEi).1⟩

end

end Uniruledness.AbelianCover
