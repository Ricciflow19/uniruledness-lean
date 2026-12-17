import Uniruledness.AbelianCover.CutoffAffineFeature
import Uniruledness.AbelianCover.ManifoldAffinePerturbationCollision

/-! Relative perturbations avoid self-intersections and
high-codimension obstacles while fixing the zero set of the cutoff. -/

namespace Uniruledness.AbelianCover

open Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {V E D D' F X Y M : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ, D) ∞ X] [SecondCountableTopology X]
  [TopologicalSpace Y] [ChartedSpace D' Y] [IsManifold 𝓘(ℝ, D') ∞ Y] [SecondCountableTopology Y]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

local notation "Par" => (V × ℝ) →L[ℝ] E

set_option maxHeartbeats 7200000 in
/-- When the dimension inequalities hold, a dense set of
relative affine perturbations removes collisions involving an
active point and avoids a prescribed smooth obstacle there. -/
theorem exists_dense_cutoffAffine_relative_collision_avoidance
    {U : Set E} (hU : IsOpen U) {h : X → E} {s : X → V} {χ : X → ℝ}
    {k : Y → E} {r : E → M}
    (hh : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ h)
    (hs : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ s) (hInj : Injective s)
    (hχ : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, ℝ) ∞ χ)
    (hk : ContMDiff 𝓘(ℝ, D') 𝓘(ℝ, E) ∞ k) (hkU : MapsTo k univ U)
    (hr : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ r U)
    (hSub : ∀ y ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) r y))
    (hSelfDim : 2 * finrank ℝ D < finrank ℝ F)
    (hObstacleDim : finrank ℝ D + finrank ℝ D' < finrank ℝ F) (hPar : 0 < finrank ℝ Par)
    {K : Set X} (hBaseInj : InjOn (r ∘ h) (K ∩ {x | χ x = 0})) :
    ∃ G : Set Par, Dense G ∧ dimH Gᶜ < (finrank ℝ Par : ENNReal) ∧
      ∀ A ∈ G, MapsTo (linearFeaturePerturbedValue h (cutoffAffineFeature χ s) A) K U →
        let g := r ∘ linearFeaturePerturbedValue h (cutoffAffineFeature χ s) A
        InjOn g K ∧ Disjoint (g '' (K ∩ {x | χ x ≠ 0})) (range (r ∘ k)) ∧
        ∀ x ∈ K, χ x = 0 → g x = r (h x) := by
  let S₀ : Set (X × X) := {z | z.1 ≠ z.2 ∧ χ z.1 ≠ 0}
  let S₁ : Set (X × Y) := {z | χ z.1 ≠ 0}
  let v := cutoffAffineFeature χ s
  let w : Y → V × ℝ := fun _ => 0
  let B₀ := linearFeatureCollisionParameters U h v h v r S₀
  let B₁ := linearFeatureCollisionParameters U h v k w r S₁
  have hv : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, V × ℝ) ∞ v := hχ.smul (hs.prodMk_space contMDiff_const)
  have hw : ContMDiff 𝓘(ℝ, D') 𝓘(ℝ, V × ℝ) ∞ w := contMDiff_const
  have hSep₀ (x y : X) (hxy : (x, y) ∈ S₀) (z : E) :
      ∃ A : Par, A (v x) = z ∧ A (v y) = 0 :=
    exists_cutoffAffineFeature_two_values (hInj.ne hxy.1) hxy.2 z
  have hSep₁ (x : X) (y : Y) (hx : (x, y) ∈ S₁) (z : E) :
      ∃ A : Par, A (v x) = z ∧ A (w y) = 0 := by
    let B : Par := (ContinuousLinearMap.snd ℝ V ℝ).smulRight ((χ x)⁻¹ • z)
    refine ⟨B, ?_, map_zero B⟩
    change ((χ x * 1 : ℝ) • ((χ x)⁻¹ • z)) = z
    rw [mul_one, smul_smul, mul_inv_cancel₀ hx, one_smul]
  have hB₀ := dimH_linearFeatureCollisionParameters_le hU hh hv hh hv hSep₀ hr hSub
  have hB₁ := dimH_linearFeatureCollisionParameters_le hU hh hv hk hw hSep₁ hr hSub
  have hDim₀ : finrank ℝ (Par × (D × D)) - finrank ℝ F < finrank ℝ Par := by
    rw [Module.finrank_prod, Module.finrank_prod]
    omega
  have hDim₁ : finrank ℝ (Par × (D × D')) - finrank ℝ F < finrank ℝ Par := by
    rw [Module.finrank_prod, Module.finrank_prod]
    omega
  have hRank : dimH (B₀ ∪ B₁) < (finrank ℝ Par : ENNReal) := by
    rw [dimH_union]
    exact max_lt (hB₀.trans_lt (Nat.cast_lt.mpr hDim₀)) (hB₁.trans_lt (Nat.cast_lt.mpr hDim₁))
  refine ⟨(B₀ ∪ B₁)ᶜ, dense_compl_of_dimH_lt_finrank hRank, by rwa [compl_compl], ?_⟩
  intro A hA hAU
  let g := r ∘ linearFeaturePerturbedValue h v A
  have hFix (x : X) (hx : χ x = 0) : g x = r (h x) := by
    simp [g, v, linearFeaturePerturbedValue, cutoffAffineFeature, hx]
  have hNo₀ (x y : X) (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) (hχx : χ x ≠ 0) :
      g x ≠ g y := fun he => hA (Or.inl ⟨(A, x, y), ⟨⟨hxy, hχx⟩, hAU hx, hAU hy, he⟩, rfl⟩)
  refine ⟨?_, disjoint_left.mpr ?_, fun x _ hx => hFix x hx⟩
  · intro x hx y hy hxy
    by_contra hne
    by_cases hχx : χ x = 0
    · by_cases hχy : χ y = 0
      · exact hne (hBaseInj ⟨hx, hχx⟩ ⟨hy, hχy⟩ ((hFix x hχx).symm.trans (hxy.trans (hFix y hχy))))
      · exact (hNo₀ y x hy hx (fun he => hne he.symm) hχy) hxy.symm
    · exact (hNo₀ x y hx hy hne hχx) hxy
  · rintro _ ⟨x, ⟨hx, hχx⟩, rfl⟩ ⟨y, hy⟩
    have hY (y : Y) : linearFeaturePerturbedValue k w A y = k y := by
      simp [linearFeaturePerturbedValue, w]
    have hYU : linearFeaturePerturbedValue k w A y ∈ U := hY y ▸ hkU (mem_univ y)
    have he : g x = r (linearFeaturePerturbedValue k w A y) := (hY y).symm ▸ hy.symm
    exact hA (Or.inr ⟨(A, x, y), ⟨hχx, hAU hx, hYU, he⟩, rfl⟩)

end

end Uniruledness.AbelianCover
