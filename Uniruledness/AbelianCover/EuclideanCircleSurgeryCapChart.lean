import Uniruledness.AbelianCover.CircleSurgeryWithPrescribedCutoff
import Uniruledness.AbelianCover.FramedSurgeryCapGlobalChart

/-! The framed circle surgery cap admits a single global chart
compatible with its native smooth structure. -/

namespace Uniruledness.AbelianCover

open Metric Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

local instance euclideanCircleSurgeryCapCoreDimension : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩
local instance euclideanCircleSurgeryCapNormalDimension (n : ℕ) : Fact (finrank ℝ (Euc (n + 1)) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

set_option maxHeartbeats 8300000 in
/-- A full-source Euclidean chart compatible with the cap's native
smooth structure. -/
theorem exists_circleSurgeryCap_global_euclidean_chart {n : ℕ} {b : ℝ} (hb : 0 < b)
    (q : sphere (0 : Euc (n + 1)) 1) :
    letI := circleSurgeryCapEuclideanChartedSpace n b
    ∃ C : PartialDiffeomorph (J (Euc (n + 2))) (J (Euc (n + 2))) (circleSurgeryCap n b) (Euc (n + 2)) ∞,
      C.source = univ := by
  let K := circleSurgeryCap n b
  let : ChartedSpace (ℂ × Euc n) K := inferInstanceAs (ChartedSpace (ModelProd ℂ (Euc n)) K)
  let := circleSurgeryCapEuclideanChartedSpace n b
  have hN : IsManifold ((J ℂ).prod (𝓡 n)) ∞ K := by infer_instance
  let : IsManifold (J (ℂ × Euc n)) ∞ K := by
    rw [show J (ℂ × Euc n) = (J ℂ).prod (𝓡 n) from modelWithCornersSelf_prod]
    exact hN
  let D := diffeomorphToRealLinearChartedSpace (M := K) (n := ∞) (circleSurgeryCapModelCoordinates n)
  obtain ⟨C, hC, hInt⟩ := exists_halfSpace_surgeryCap_global_chart (E := ℂ) (m := 1) (n := n) q hb
  let P := expFirstPartialDiffeomorph (1 + n + 1)
  let C₀ : PartialDiffeomorph (J (ℂ × Euc n)) (𝓡∂ (1 + n + 1)) K
      (EuclideanHalfSpace (1 + n + 1)) ∞ :=
    { toPartialEquiv := C.toPartialEquiv
      open_source := C.open_source
      open_target := C.open_target
      contMDiffOn_toFun := by
        rw [show J (ℂ × Euc n) = (J ℂ).prod (𝓡 n) from modelWithCornersSelf_prod]
        exact C.contMDiffOn_toFun
      contMDiffOn_invFun := by
        rw [show J (ℂ × Euc n) = (J ℂ).prod (𝓡 n) from modelWithCornersSelf_prod]
        exact C.contMDiffOn_invFun }
  have hC₀ : C₀.source = univ := hC
  have hC₀Int : C₀.target ⊆ P.symm.source := hInt
  let T := (D.symm.toPartialDiffeomorph.trans C₀).trans P.symm
  have hTs : T.source = univ := by
    ext x
    change ((x ∈ univ ∧ D.symm x ∈ C₀.source) ∧ C₀ (D.symm x) ∈ P.symm.source) ↔ x ∈ univ
    rw [hC₀]
    exact ⟨fun _ => mem_univ _, fun hx => ⟨⟨hx, mem_univ _⟩,
      hC₀Int (C₀.map_source (hC₀.symm ▸ mem_univ _))⟩⟩
  let L : Euc (1 + n + 1) ≃L[ℝ] Euc (n + 2) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega)
  let F : Euc (1 + n + 1) ≃ₘ^∞⟮J (Euc (1 + n + 1)), J (Euc (n + 2))⟯ Euc (n + 2) :=
    { toEquiv := L.toEquiv
      contMDiff_toFun := L.contDiff.contMDiff
      contMDiff_invFun := L.symm.contDiff.contMDiff }
  exact ⟨T.trans F.toPartialDiffeomorph, by
    ext x
    change (x ∈ T.source ∧ F (T x) ∈ univ) ↔ x ∈ univ
    rw [hTs]
    simp⟩

end

end Uniruledness.AbelianCover
