import Uniruledness.AbelianCover.RelativeCoordinateDomainEmbeddingApprox
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-! Relative general position on a compact coordinate domain
with values in a compact smooth manifold. -/

namespace Uniruledness.AbelianCover

open Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D D' F Y M : Type}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Y] [ChartedSpace D' Y] [IsManifold 𝓘(ℝ, D') ∞ Y] [SecondCountableTopology Y]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]

set_option maxHeartbeats 6500000 in
/-- A continuous map of a compact coordinate domain into a
compact manifold has a relative smooth immersed embedding
approximation under the general-position dimension bounds.
The map avoids a prescribed smooth obstacle off the fixed subset,
and a compact marked part stays in its chosen open region. -/
theorem exists_relative_immersed_embedding_into_compact_manifold_in_open_region
    (f : C(D, M)) {K L O : Set D} (hK : IsCompact K) (hL : IsClosed L) (hLK : L ⊆ K)
    (hO : IsOpen O) (hLO : L ⊆ O) (hSmooth : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ f O)
    {k : Y → M} (hk : ContMDiff 𝓘(ℝ, D') 𝓘(ℝ, F) ∞ k)
    (hSelfDim : 2 * finrank ℝ D < finrank ℝ F)
    (hObstacleDim : finrank ℝ D + finrank ℝ D' < finrank ℝ F)
    (hBaseInj : InjOn f L)
    (hBaseImm : ∀ x ∈ L, Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) f x))
    {A : Set D} (hA : IsCompact A) (hAK : A ⊆ K)
    {W : Set M} (hW : IsOpen W) (hRegion : MapsTo f A W) :
    ∃ g : D → M, ∃ hg : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ g K,
      IsClosedEmbedding (fun x : K => g x.val) ∧
      (∀ x ∈ K, Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) g x)) ∧
      Disjoint (g '' (K \ L)) (range k) ∧ MapsTo g A W ∧
      (f.comp (ContinuousMap.subtypeVal K)).HomotopicRel
        ⟨fun x => g x.val, continuousOn_iff_continuous_domRestrict.mp hg.continuousOn⟩
        (Subtype.val ⁻¹' L) := by
  obtain ⟨n, e, he, hEmb, hImm⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, F)) (M := M)
  let E := EuclideanSpace ℝ (Fin n)
  let j : C(M, E) := ⟨e, he.continuous⟩
  let r := compactNearestPoint j
  obtain ⟨U, hU, hImage, hr, hSub⟩ :=
    compact_immersion_nearestPoint_smooth_submersion_on_neighborhood j he hEmb.injective hImm
  have hInv (x : M) : r (j x) = x := compactNearestPoint_leftInverse j hEmb.injective x
  let h := j.comp f
  let k' := j ∘ k
  have hh : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ h O := he.comp_contMDiffOn hSmooth
  have hk' : ContMDiff 𝓘(ℝ, D') 𝓘(ℝ, E) ∞ k' := he.comp hk
  have hR : r ∘ h = f := funext fun x => hInv (f x)
  have hRK : r ∘ k' = k := funext fun x => hInv (k x)
  let : Nontrivial F := Module.nontrivial_of_finrank_pos ((Nat.zero_le _).trans_lt hSelfDim)
  let m := Classical.choice (inferInstance : Nonempty M)
  have : Nontrivial (TangentSpace 𝓘(ℝ, F) m) := ‹Nontrivial F›
  let : Nontrivial E := (hImm m).nontrivial
  obtain ⟨g, hg, hEmbed, hImmG, hDisj, hMarked, hHom⟩ :=
    exists_relative_coordinateDomain_immersed_embedding_in_open_region hU hr hSub
      h hK hL hLK hO hLO hh.contDiffOn (fun x _ => hImage (mem_range_self (f x))) hk'
      (fun x _ => hImage (mem_range_self (k x))) hSelfDim hObstacleDim
      (hR.symm ▸ hBaseInj) (hR.symm ▸ hBaseImm) hA hAK hW (hR.symm ▸ hRegion)
  refine ⟨g, hg, hEmbed, hImmG, hRK ▸ hDisj, hMarked, ?_⟩
  have hSource : (⟨fun x : K => r (h x.val),
      hr.continuousOn.comp_continuous (h.continuous.comp continuous_subtype_val)
        (fun x => hImage (mem_range_self (f x.val)))⟩ : C(K, M)) =
        f.comp (ContinuousMap.subtypeVal K) := by
    ext x
    exact hInv (f x.val)
  rw [← hSource]
  exact hHom

set_option maxHeartbeats 6500000 in
/-- A continuous map of a compact coordinate domain into a
compact manifold has a relative smooth immersed embedding
approximation under the general-position dimension bounds.
The map avoids a prescribed smooth obstacle off the fixed subset. -/
theorem exists_relative_immersed_embedding_into_compact_manifold
    (f : C(D, M)) {K L O : Set D} (hK : IsCompact K) (hL : IsClosed L) (hLK : L ⊆ K)
    (hO : IsOpen O) (hLO : L ⊆ O) (hSmooth : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ f O)
    {k : Y → M} (hk : ContMDiff 𝓘(ℝ, D') 𝓘(ℝ, F) ∞ k)
    (hSelfDim : 2 * finrank ℝ D < finrank ℝ F)
    (hObstacleDim : finrank ℝ D + finrank ℝ D' < finrank ℝ F)
    (hBaseInj : InjOn f L)
    (hBaseImm : ∀ x ∈ L, Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) f x)) :
    ∃ g : D → M, ∃ hg : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ g K,
      IsClosedEmbedding (fun x : K => g x.val) ∧
      (∀ x ∈ K, Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) g x)) ∧
      Disjoint (g '' (K \ L)) (range k) ∧
      (f.comp (ContinuousMap.subtypeVal K)).HomotopicRel
        ⟨fun x => g x.val, continuousOn_iff_continuous_domRestrict.mp hg.continuousOn⟩
        (Subtype.val ⁻¹' L) := by
  obtain ⟨g, hg, hEmb, hImm, hDisj, _, hHom⟩ :=
    exists_relative_immersed_embedding_into_compact_manifold_in_open_region f hK hL hLK hO hLO hSmooth
      hk hSelfDim hObstacleDim hBaseInj hBaseImm isCompact_empty (empty_subset K) isOpen_univ (fun _ hx => hx.elim)
  exact ⟨g, hg, hEmb, hImm, hDisj, hHom⟩

end

end Uniruledness.AbelianCover
