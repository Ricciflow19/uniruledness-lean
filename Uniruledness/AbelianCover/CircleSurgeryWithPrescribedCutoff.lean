import Uniruledness.AbelianCover.FramedSurgeryCompactGluing
import Uniruledness.AbelianCover.OpenOverlapDiffeomorphism
import Uniruledness.AbelianCover.DisjointFramedCircleTubes
import Uniruledness.AbelianCover.RealLinearManifoldModel

/-! Circle surgery can use a prescribed continuous radial cutoff
and the same Euclidean model on the exterior and the cap. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1

/-- The open cap used for circle surgery in dimension `n + 2`. -/
abbrev circleSurgeryCap (n : ℕ) (b : ℝ) : Opens (ℂ × Sphere n) :=
  ⟨{z | ‖z.1‖ < b}, isOpen_lt continuous_fst.norm continuous_const⟩

/-- Linear model coordinates for the cap of a framed circle surgery. -/
def circleSurgeryCapModelCoordinates (n : ℕ) : (ℂ × Euc n) ≃L[ℝ] Euc (n + 2) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    change finrank ℝ (ℂ × Euc n) = finrank ℝ (Euc (n + 2))
    rw [finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega)

local instance circleSurgeryCapCoreDimension : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
local instance circleSurgeryCapSphereDimension (n : ℕ) : Fact (finrank ℝ (Euc (n + 1)) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Use Euclidean coordinates for the smooth cap atlas. -/
@[instance_reducible]
def circleSurgeryCapEuclideanChartedSpace (n : ℕ) (b : ℝ) :
    ChartedSpace (Euc (n + 2)) (circleSurgeryCap n b) :=
  let K := circleSurgeryCap n b
  let : ChartedSpace (ℂ × Euc n) K :=
    inferInstanceAs (ChartedSpace (ModelProd ℂ (Euc n)) K)
  realLinearChartedSpace (circleSurgeryCapModelCoordinates n)

/-- The global Euclidean model on the cap describes its native
product smooth structure. -/
theorem circleSurgeryCap_isManifold (n : ℕ) (b : ℝ) :
    letI := circleSurgeryCapEuclideanChartedSpace n b
    IsManifold (J (Euc (n + 2))) ∞ (circleSurgeryCap n b) := by
  let K := circleSurgeryCap n b
  let : ChartedSpace (ℂ × Euc n) K := inferInstanceAs (ChartedSpace (ModelProd ℂ (Euc n)) K)
  have hN : IsManifold ((J ℂ).prod (𝓡 n)) ∞ K := by infer_instance
  let : IsManifold (J (ℂ × Euc n)) ∞ K := by
    rw [show J (ℂ × Euc n) = (J ℂ).prod (𝓡 n) from modelWithCornersSelf_prod]
    exact hN
  exact realLinearChartedSpace_isManifold (circleSurgeryCapModelCoordinates n)

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] {n : ℕ}
  [ChartedSpace (Euc (n + 2)) M] [IsManifold (J (Euc (n + 2))) ∞ M]

set_option maxHeartbeats 7500000 in
/-- Framed circle surgery at the specified cutoff, with the exact
overlap formula and the retained piece inclusion smooth. -/
theorem exists_framedCircleSurgery_of_prescribed_cutoff
    (A : FramedInteriorCircleTube (J (Euc (n + 2))) M (n + 1)) (q₀ : Sphere n)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < A.radius)
    (ρ : M → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (A.tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = A.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b)) :
    let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
    let K := circleSurgeryCap n b
    letI := circleSurgeryCapEuclideanChartedSpace n b
    letI := circleSurgeryCap_isManifold n b
    ∃ e : OpenPartialHomeomorph U K,
      e.source = {x | ρ x.val < b} ∧ e.target = {y | a < ‖y.val.1‖} ∧
      (∀ x ∈ e.source, let z := A.tube.symm x.val;
        (e x).val.1 = ρ x.val • z.1.val ∧ (e x).val.2.val = (ρ x.val)⁻¹ • z.2) ∧
      (∀ x ∈ e.source, ρ x.val = ‖(e x).val.1‖) ∧
      (∀ x ∈ e.source, ∃ r : ℝ, ∃ p : Circle, ∃ q : Sphere n,
        r ∈ Ioo a b ∧ x.val = A.tube (p, r • q.val) ∧ (e x).val = (r • p.val, q)) ∧
      ∃ (he : ContMDiffOn (J (Euc (n + 2))) (J (Euc (n + 2))) ∞ e e.source)
        (hei : ContMDiffOn (J (Euc (n + 2))) (J (Euc (n + 2))) ∞ e.symm e.target),
        letI := openOverlapChartedSpace (E := Euc (n + 2)) e
        letI := openOverlapGlue_isManifold e he hei
        CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
        IsLocalDiffeomorph (J (Euc (n + 2))) (J (Euc (n + 2))) ∞ (openOverlapGlueInl e) := by
  let K := circleSurgeryCap n b
  let I := J (Euc (n + 2))
  let : ChartedSpace (ℂ × Euc n) K := inferInstanceAs (ChartedSpace (ModelProd ℂ (Euc n)) K)
  let := circleSurgeryCapEuclideanChartedSpace n b
  let : IsManifold I ∞ K := circleSurgeryCap_isManifold n b
  have hN : IsManifold ((J ℂ).prod (𝓡 n)) ∞ K := by infer_instance
  let : IsManifold (J (ℂ × Euc n)) ∞ K := by
    rw [show J (ℂ × Euc n) = (J ℂ).prod (𝓡 n) from modelWithCornersSelf_prod]
    exact hN
  obtain ⟨e, _, hES, hET, hOverlap, hSwap, hPolar, he, hei, hC, hT, _⟩ :=
    exists_framedSurgery_compactHausdorff_of_cutoff I (m := 1) (n := n) (1 : Circle) q₀ A.tube
      A.smooth A.inv_smooth ha (show a < (a + b) / 2 by linarith)
      (show (a + b) / 2 < b by linarith) hb A.tube_source ρ hρ hRadius hBelow
  let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
  change OpenPartialHomeomorph U K at e
  have hTo : ContMDiff (J (ℂ × Euc n)) I ∞ (id : K → K) :=
    contMDiff_id_to_realLinearChartedSpace (circleSurgeryCapModelCoordinates n)
  have hFrom : ContMDiff I (J (ℂ × Euc n)) ∞ (id : K → K) :=
    contMDiff_id_from_realLinearChartedSpace (circleSurgeryCapModelCoordinates n)
  have hG : ContMDiffOn I (J (ℂ × Euc n)) ∞ e e.source := by
    rw [show J (ℂ × Euc n) = (J ℂ).prod (𝓡 n) from modelWithCornersSelf_prod]
    exact he
  have hGi : ContMDiffOn (J (ℂ × Euc n)) I ∞ e.symm e.target := by
    rw [show J (ℂ × Euc n) = (J ℂ).prod (𝓡 n) from modelWithCornersSelf_prod]
    exact hei
  have hE : ContMDiffOn I I ∞ e e.source := hTo.comp_contMDiffOn hG
  have hEi : ContMDiffOn I I ∞ e.symm e.target := hGi.comp hFrom.contMDiffOn (fun _ h => h)
  have hAnn (x : U) (hx : x ∈ e.source) :
      ∃ r : ℝ, ∃ p : Circle, ∃ q : Sphere n,
        r ∈ Ioo a b ∧ x.val = A.tube (p, r • q.val) ∧ (e x).val = (r • p.val, q) := by
    obtain ⟨t, p, q, ht, hX, hY⟩ := hPolar x hx
    exact ⟨Real.exp t, p, q,
      ⟨(Real.log_lt_iff_lt_exp ha).mp ht.1, (Real.lt_log_iff_exp_lt (ha.trans hab)).mp ht.2⟩, hX, hY⟩
  exact ⟨e, hES, hET, hSwap, hOverlap, hAnn, hE, hEi, hC, hT,
    (openOverlapGlue_isLocalDiffeomorph_inclusions e hE hEi).1⟩

end

end Uniruledness.AbelianCover
