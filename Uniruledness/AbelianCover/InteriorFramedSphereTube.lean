import Uniruledness.AbelianCover.ContinuousBundleEmbeddingFrameTransfer
import Uniruledness.AbelianCover.FramedSphereFromProjectedNormal
import Uniruledness.AbelianCover.InteriorOpenEmbeddingInverse
import Uniruledness.AbelianCover.RealModelTangentMaps
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-! A framed smooth embedded sphere in the interior of a compact
manifold with corners has a framed tube in that interior. -/

namespace Uniruledness.AbelianCover

open Bundle Function Metric Module Set TopologicalSpace Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev SphereSpace := EuclideanSpace ℝ (Fin 3)
private abbrev TwoSphere := sphere (0 : SphereSpace) 1
local instance interiorSphereFinrank : Fact (finrank ℝ SphereSpace = 2 + 1) := ⟨by simp [SphereSpace]⟩

variable {D H M E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ D H) [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 9000000 in
/-- A continuous frame of the pulled-back tangent space in any
continuous Euclidean bundle embedding suffices for a smooth
framed sphere tube in the interior. -/
theorem interiorSphereEmbedding_exists_framed_normal_tube
    {r : ℕ} (hr : 3 ≤ r) (hRank : finrank ℝ D = 2 + r)
    (p : TwoSphere) (s : C(TwoSphere, M)) (hInside : ∀ x, s x ∈ I.interior M)
    (hs : ContMDiff (𝓡 2) I ∞ s) (hsInj : Injective s)
    (hsImm : ∀ x, Injective (mfderiv (𝓡 2) I s x))
    (G : ∀ q : M, TangentSpace I q →ₗ[ℝ] E)
    (hG : Continuous (fun v : TangentBundle I M => G v.proj v.2))
    (hGInj : ∀ q, Injective (G q))
    (b : C(TwoSphere, Fin (r + 2) → E)) (hb : ∀ x, Orthonormal ℝ (b x))
    (hSpan : ∀ x, Submodule.span ℝ (range (b x)) = (G (s x)).range) :
    ∃ R > 0, ∃ tube : OpenPartialHomeomorph (TwoSphere × EuclideanSpace ℝ (Fin r)) M,
      tube.source = univ ×ˢ ball (0 : EuclideanSpace ℝ (Fin r)) R ∧
      (∀ x, tube (x, 0) = s x) ∧ tube.target ⊆ I.interior M ∧
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin r))) I ∞ tube tube.source ∧
      ContMDiffOn I ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin r))) ∞ tube.symm tube.target := by
  let M' := manifoldInteriorOpen I (M := M)
  let : ChartedSpace D M' := boundarylessInteriorChartedSpace I
  have : IsManifold 𝓘(ℝ, D) ∞ M' := boundarylessInterior_isManifold I
  let s' : C(TwoSphere, M') := ⟨fun x => ⟨s x, hInside x⟩, s.continuous.subtype_mk _⟩
  have hS' : ContMDiff (𝓡 2) 𝓘(ℝ, D) ∞ s' := (boundarylessInterior_contMDiff_into_iff I (𝓡 2) s').mpr hs
  let F := Fin (r + 2) → ℝ
  let L : D ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by
    rw [show finrank ℝ F = r + 2 by simp [F, Module.finrank_fintype_fun_eq_card], hRank]
    omega)
  let : ChartedSpace F M' := realLinearChartedSpace L
  have : IsManifold 𝓘(ℝ, F) ∞ M' := realLinearChartedSpace_isManifold L
  have hTo : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, F) ∞ (id : M' → M') :=
    contMDiff_id_to_realLinearChartedSpace L
  have hFrom : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, D) ∞ (id : M' → M') :=
    contMDiff_id_from_realLinearChartedSpace L
  have hS'' : ContMDiff (𝓡 2) 𝓘(ℝ, F) ∞ s' := hTo.comp hS'
  have hSInj : Injective s' := fun _ _ h => hsInj (congrArg Subtype.val h)
  let j : M' → M := Subtype.val
  have hJbase : ContMDiff 𝓘(ℝ, D) I ∞ j := boundarylessInterior_contMDiff_inclusion I
  have hJ : ContMDiff 𝓘(ℝ, F) I ∞ j := hJbase.comp hFrom
  have hJder (q : M') : mfderiv 𝓘(ℝ, F) I j q = (L.symm : F →L[ℝ] D) := by
    change mfderiv 𝓘(ℝ, F) I (j ∘ id) q = _
    rw [mfderiv_comp q ((hJbase q).mdifferentiableAt (by simp)) ((hFrom q).mdifferentiableAt (by simp))]
    change (mfderiv 𝓘(ℝ, D) I Subtype.val q : D →L[ℝ] D).comp
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, D) (id : M' → M') q) = (L.symm : F →L[ℝ] D)
    rw [boundarylessInterior_mfderiv_inclusion I q, mfderiv_id_from_realLinearChartedSpace L q]
    ext u
    rfl
  have hSImm (x : TwoSphere) : Injective (mfderiv (𝓡 2) 𝓘(ℝ, F) s' x) := by
    have h := hsImm x
    change Injective (mfderiv (𝓡 2) I (j ∘ s') x) at h
    rw [mfderiv_comp x ((hJ (s' x)).mdifferentiableAt (by simp)) ((hS'' x).mdifferentiableAt (by simp))] at h
    intro a b hab
    exact h (congrArg (mfderiv 𝓘(ℝ, F) I j (s' x)) hab)
  obtain ⟨k, e, he, _, heImm⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  let V := EuclideanSpace ℝ (Fin k)
  let e₀ : M' → V := e ∘ j
  have he₀ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ e₀ := he.comp hJ
  have hEDer (q : M') : mvfderiv 𝓘(ℝ, F) e₀ q = (mvfderiv I e (j q)).comp (L.symm : F →L[ℝ] D) := by
    change mvfderiv 𝓘(ℝ, F) (e ∘ j) q = _
    rw [mvfderiv_comp q ((he (j q)).mdifferentiableAt (by simp)) ((hJ q).mdifferentiableAt (by simp)), hJder q]
    rfl
  have he₀Imm (q : M') : Injective (mvfderiv 𝓘(ℝ, F) e₀ q) := by
    rw [hEDer]
    exact (heImm (j q)).comp L.symm.injective
  let K (q : M) : TangentSpace I q →ₗ[ℝ] V := (mvfderiv I e q).toLinearMap
  have hK : Continuous (fun v : TangentBundle I M => K v.proj v.2) := by
    have ht := he.continuous_tangentMap (by simp)
    have hS := (contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℝ, V) (n := ∞)).continuous
    exact hS.comp ht
  obtain ⟨c, hc, hSpanK⟩ := exists_orthonormalFrame_transfer_bundleEmbedding
    G hG hGInj K hK heImm s b hb hSpan
  have hSpan₀ (x : TwoSphere) :
      Submodule.span ℝ (range (c x)) = (mvfderiv 𝓘(ℝ, F) e₀ (s' x)).range := by
    rw [hSpanK, hEDer]
    exact (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr L.symm.surjective)).symm
  obtain ⟨R, hR, v, hv, hv0, hvSmooth, hvSymm⟩ :=
    sphereEmbedding_exists_framed_normal_tube hr
      (show 2 + r = Fintype.card (Fin (r + 2)) by simp; omega) p
      hS'' hSInj hSImm he₀ he₀Imm c hc hSpan₀
  let j' := M'.openPartialHomeomorphSubtypeCoe ⟨s' p⟩
  let tube := v.trans j'
  have hSource : tube.source = v.source := by
    rw [OpenPartialHomeomorph.trans_source, Opens.openPartialHomeomorphSubtypeCoe_source, preimage_univ, inter_univ]
  have hTarget : tube.target ⊆ j'.target := by rw [OpenPartialHomeomorph.trans_target]; exact inter_subset_left
  have hJSymm : ContMDiffOn I 𝓘(ℝ, F) ∞ j'.symm j'.target :=
    hTo.comp_contMDiffOn (boundarylessInterior_contMDiffOn_inclusion_symm I ⟨s' p⟩)
  refine ⟨R, hR, tube, hSource.trans hv, ?_, ?_, ?_, ?_⟩
  · intro x
    change (v (x, 0)).val = s x
    rw [hv0]
    rfl
  · intro x hx
    have hx' := hTarget hx
    change x ∈ (M'.openPartialHomeomorphSubtypeCoe ⟨s' p⟩).target at hx'
    rwa [Opens.openPartialHomeomorphSubtypeCoe_target] at hx' 
  · rw [hSource]
    exact hJ.comp_contMDiffOn hvSmooth
  · change ContMDiffOn I ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin r))) ∞
      (v.symm ∘ j'.symm) tube.target
    exact hvSymm.comp (hJSymm.mono hTarget) (fun y hy => hy.2)

end

end Uniruledness.AbelianCover
