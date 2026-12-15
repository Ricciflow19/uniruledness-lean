import Uniruledness.AbelianCover.RegularHeightVectorField

/-! A compactly supported unit lift agreeing with prescribed collar data. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev Tangent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] := TangentSpace (M := M) (Model E)

set_option maxHeartbeats 3600000 in
/-- A height regular on a compact set admits a compactly supported
unit lift there. A given smooth unit lift on a collar can be kept
exactly on its closed core. -/
theorem exists_compactlySupported_unitHeightVectorField_matching
    (f : M → ℝ) (hf : ContMDiff (Model E) 𝓘(ℝ, ℝ) ∞ f)
    {K A U : Set M} (hK : IsCompact K) (hA : IsClosed A) (hAK : A ⊆ K)
    (hU : IsOpen U) (hAU : A ⊆ U)
    (hRegular : ∀ x ∈ K, mfderiv (Model E) 𝓘(ℝ, ℝ) f x ≠ 0)
    (W₀ : ∀ x : M, Tangent E x)
    (hW₀ : ContMDiffOn (Model E) ((Model E).prod (Model E)) ∞ (fun y => TotalSpace.mk' E y (W₀ y)) U)
    (hUnit₀ : ∀ x ∈ U ∩ K, mfderiv (Model E) 𝓘(ℝ, ℝ) f x (W₀ x) = (1 : ℝ)) :
    ∃ (C : Set M) (W : ∀ x : M, Tangent E x),
      IsCompact C ∧ (∀ x ∉ C, W x = 0) ∧
      ContMDiff (Model E) ((Model E).prod (Model E)) ∞ (fun y => TotalSpace.mk' E y (W y)) ∧
      (∀ x ∈ K, mfderiv (Model E) 𝓘(ℝ, ℝ) f x (W x) = (1 : ℝ)) ∧
      ∀ x ∈ A, W x = W₀ x := by
  classical
  let : IsManifold (Model E) (∞ + 1) M := by simpa using (inferInstance : IsManifold (Model E) ∞ M)
  let D (x : M) : Tangent E x →L[ℝ] ℝ := mfderiv (Model E) 𝓘(ℝ, ℝ) f x
  let S (x : M) : Set (Tangent E x) := if x ∈ A then {W₀ x} else if x ∈ K then D x ⁻¹' {1} else univ
  have hS (x : M) : Convex ℝ (S x) := by
    by_cases ha : x ∈ A
    · rw [show S x = {W₀ x} from ite_eq_left ha]
      exact convex_singleton _
    · by_cases hk : x ∈ K
      · rw [show S x = D x ⁻¹' {1} from by simp only [S, ite_eq_right ha, ite_eq_left hk]]
        exact (convex_singleton (1 : ℝ)).linear_preimage (D x).toLinearMap
      · rw [show S x = univ from by simp only [S, ite_eq_right ha, ite_eq_right hk]]
        exact convex_univ
  have hLoc (x : M) : ∃ V ∈ 𝓝 x, ∃ W₁ : ∀ y : M, Tangent E y,
      ContMDiffOn (Model E) ((Model E).prod (Model E)) ∞
        (fun y => TotalSpace.mk' E y (W₁ y)) V ∧ ∀ y ∈ V, W₁ y ∈ S y := by
    by_cases ha : x ∈ A
    · refine ⟨U, hU.mem_nhds (hAU ha), W₀, hW₀, ?_⟩
      intro y hy
      by_cases hyA : y ∈ A
      · simp only [S, ite_eq_left hyA, mem_singleton_iff]
      · by_cases hyK : y ∈ K
        · have hDY : D y (W₀ y) = 1 := hUnit₀ y ⟨hy, hyK⟩
          simpa only [S, ite_eq_right hyA, ite_eq_left hyK, mem_preimage, mem_singleton_iff] using hDY
        · exact show W₀ y ∈ S y by simp [S, hyA, hyK]
    · by_cases hk : x ∈ K
      · obtain ⟨V, hV, W₁, hW₁, hUnit⟩ := exists_local_unitHeightVectorField f hf x (hRegular x hk)
        refine ⟨V ∩ Aᶜ, inter_mem hV (hA.isOpen_compl.mem_nhds ha), W₁,
          hW₁.mono inter_subset_left, ?_⟩
        intro y hy
        have hyA : y ∉ A := hy.2
        by_cases hyK : y ∈ K
        · have hDY : D y (W₁ y) = 1 := hUnit y hy.1
          simpa only [S, ite_eq_right hyA, ite_eq_left hyK, mem_preimage, mem_singleton_iff] using hDY
        · exact show W₁ y ∈ S y by simp [S, hyA, hyK]
      · refine ⟨Kᶜ, hK.isClosed.isOpen_compl.mem_nhds hk, fun _ => 0, contMDiffOn_zeroSection ℝ (Tangent E (M := M)), ?_⟩
        intro y hy
        have hyK : y ∉ K := hy
        have hyA : y ∉ A := fun h => hyK (hAK h)
        simp [S, hyA, hyK]
  obtain ⟨G, hG⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := Model E) (n := ⊤)
    (F_fiber := E) (Tangent E (M := M)) S hS hLoc
  have hMatch (x : M) (hx : x ∈ A) : G x = W₀ x := by
    simpa only [S, ite_eq_left hx, mem_singleton_iff] using hG x
  have hUnit (x : M) (hx : x ∈ K) : D x (G x) = 1 := by
    by_cases ha : x ∈ A
    · rw [hMatch x ha]
      exact hUnit₀ x ⟨hAU ha, hx⟩
    · simpa only [S, ite_eq_right ha, ite_eq_left hx, mem_preimage, mem_singleton_iff] using hG x
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨O, hO, hKO, _, hOC⟩ := exists_open_between_and_isCompact_closure hK isOpen_univ (subset_univ K)
  obtain ⟨χ, hχ, _, hSupport, hOne⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (I := Model E) (n := ⊤) hO hK.isClosed hKO
  let W (x : M) : Tangent E x := χ x • G x
  refine ⟨closure O, W, hOC, ?_, hχ.smul_section G.contMDiff, ?_, ?_⟩
  · intro x hx
    have hχ₀ : χ x = 0 := notMem_support.mp (hSupport.symm ▸ fun hxO => hx (subset_closure hxO))
    exact show χ x • G x = 0 by rw [hχ₀, zero_smul]
  · intro x hx
    change D x (χ x • G x) = 1
    rw [(hOne x).mp hx, one_smul, hUnit x hx]
  · intro x hx
    change χ x • G x = W₀ x
    rw [(hOne x).mp (hAK hx), one_smul, hMatch x hx]

end

end Uniruledness.AbelianCover
