import Uniruledness.AbelianCover.CircleSurgeryWithPrescribedCutoff
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph

/-! Multiplication of the cap disk radius is smooth at the center
and preserves the sphere coordinate exactly. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1

local instance capScalingDimension (n : ℕ) : Fact (finrank ℝ (Euc (n + 1)) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Positive scaling of the disk factor of a circle surgery cap
gives a diffeomorphism between the two marked cap models. -/
theorem exists_circleSurgeryCap_scaling_diffeomorph (n : ℕ) {κ b : ℝ} (hκ : 0 < κ) :
    letI := circleSurgeryCapEuclideanChartedSpace n b
    letI := circleSurgeryCapEuclideanChartedSpace n (κ * b)
    ∃ F : circleSurgeryCap n b ≃ₘ^∞⟮J (Euc (n + 2)), J (Euc (n + 2))⟯ circleSurgeryCap n (κ * b),
      ∀ y, (F y).val = (κ • y.val.1, y.val.2) := by
  let P := circleSurgeryCap n b
  let Q := circleSurgeryCap n (κ * b)
  let D : ℂ ≃ₘ^∞⟮J ℂ, J ℂ⟯ ℂ :=
    { toFun := fun z => κ • z
      invFun := fun z => κ⁻¹ • z
      left_inv := fun z => by change κ⁻¹ • (κ • z) = z; rw [smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
      right_inv := fun z => by change κ • (κ⁻¹ • z) = z; rw [smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
      contMDiff_toFun := (contDiff_id.const_smul κ : ContDiff ℝ ∞ (fun z : ℂ => κ • z)).contMDiff
      contMDiff_invFun := (contDiff_id.const_smul κ⁻¹ : ContDiff ℝ ∞ (fun z : ℂ => κ⁻¹ • z)).contMDiff }
  let S := D.prodCongr (Diffeomorph.refl (𝓡 n) (Sphere n) ∞)
  have hMem (x : ℂ × Sphere n) : S x ∈ Q ↔ x ∈ P := by
    change ‖κ • x.1‖ < κ * b ↔ ‖x.1‖ < b
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
    exact ⟨fun h => lt_of_mul_lt_mul_left h hκ.le, fun h => mul_lt_mul_of_pos_left h hκ⟩
  let F := diffeomorphRestrictOpens S P Q hMem
  let : ChartedSpace (ℂ × Euc n) P := inferInstanceAs (ChartedSpace (ModelProd ℂ (Euc n)) P)
  let : ChartedSpace (ℂ × Euc n) Q := inferInstanceAs (ChartedSpace (ModelProd ℂ (Euc n)) Q)
  have hModel : (J ℂ).prod (𝓡 n) = J (ℂ × Euc n) := modelWithCornersSelf_prod.symm
  let : IsManifold (J (ℂ × Euc n)) ∞ P := by
    rw [← hModel]
    change IsManifold ((J ℂ).prod (𝓡 n)) ∞ (circleSurgeryCap n b)
    infer_instance
  let : IsManifold (J (ℂ × Euc n)) ∞ Q := by
    rw [← hModel]
    change IsManifold ((J ℂ).prod (𝓡 n)) ∞ (circleSurgeryCap n (κ * b))
    infer_instance
  let F₀ : P ≃ₘ^∞⟮J (ℂ × Euc n), J (ℂ × Euc n)⟯ Q :=
    { toEquiv := F.toEquiv
      contMDiff_toFun := by rw [← hModel]; exact F.contMDiff
      contMDiff_invFun := by rw [← hModel]; exact F.symm.contMDiff }
  let L := circleSurgeryCapModelCoordinates n
  let D₀ := diffeomorphToRealLinearChartedSpace (M := P) (n := ∞) L
  let D₁ := diffeomorphToRealLinearChartedSpace (M := Q) (n := ∞) L
  let := circleSurgeryCapEuclideanChartedSpace n b
  let := circleSurgeryCapEuclideanChartedSpace n (κ * b)
  exact ⟨(D₀.symm.trans F₀).trans D₁, fun _ => rfl⟩

end

end Uniruledness.AbelianCover
