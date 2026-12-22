import Uniruledness.AbelianCover.OrientedCircleNormalFrame
import Uniruledness.AbelianCover.FramedSphereFromProjectedNormal
import Uniruledness.AbelianCover.InteriorSmoothEmbeddingApprox
import Uniruledness.AbelianCover.BoundaryCollarPushIntoInterior
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph
import Uniruledness.AbelianCover.RealModelTangentMaps
import Uniruledness.AbelianCover.InteriorOpenEmbeddingInverse

/-! Orientability supplies the normal framing of a smooth circle in
the interior of a compact full-boundary-collared manifold. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

local instance : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {H M A F : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

set_option maxHeartbeats 9500000 in
/-- Lift a continuous projected normal frame of an interior embedded
sphere to a smooth framed tube in the original manifold with corners. -/
theorem interiorSphere_exists_framed_tube_from_projected_normal_frame
    {m r : ℕ} [Fact (finrank ℝ A = m + 1)] {D : Type}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (I : ModelWithCorners ℝ D H) [IsManifold I ∞ M] [T2Space M]
    (hRank : finrank ℝ D = m + r) (p : sphere (0 : A) 1)
    (s : C(sphere (0 : A) 1, M)) (hInt : ∀ z, s z ∈ I.interior M)
    (hs : ContMDiff (𝓡 m) I ∞ s) (hsInj : Injective s)
    (hsImm : ∀ z, Injective (mfderiv (𝓡 m) I s z))
    {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    (heInj : ∀ x, Injective (mvfderiv I e x))
    (b : C(sphere (0 : A) 1, Fin r → F)) (hb : ∀ z, Orthonormal ℝ (b z))
    (hSpan : ∀ z, Submodule.span ℝ (range (b z)) =
      (mvfderiv I e (s z)).toLinearMap.range ⊓ (mvfderiv (𝓡 m) (e ∘ s) z).toLinearMap.rangeᗮ) :
    ∃ R > 0, ∃ tube : OpenPartialHomeomorph (sphere (0 : A) 1 × Euc r) M,
      tube.source = univ ×ˢ ball (0 : Euc r) R ∧ (∀ z, tube (z, 0) = s z) ∧
      tube.target ⊆ I.interior M ∧
      ContMDiffOn ((𝓡 m).prod 𝓘(ℝ, Euc r)) I ∞ tube tube.source ∧
      ContMDiffOn I ((𝓡 m).prod 𝓘(ℝ, Euc r)) ∞ tube.symm tube.target := by
  let M' := manifoldInteriorOpen I (M := M)
  let : ChartedSpace D M' := boundarylessInteriorChartedSpace I
  have : IsManifold 𝓘(ℝ, D) ∞ M' := boundarylessInterior_isManifold I
  let s' : C(sphere (0 : A) 1, M') := ⟨fun z => ⟨s z, hInt z⟩, s.continuous.subtype_mk hInt⟩
  have hS' : ContMDiff (𝓡 m) 𝓘(ℝ, D) ∞ s' := (boundarylessInterior_contMDiff_into_iff I (𝓡 m) s').mpr hs
  let D' := Fin (m + r) → ℝ
  let L : D ≃L[ℝ] D' := ContinuousLinearEquiv.ofFinrankEq (by simp [D', hRank])
  let : ChartedSpace D' M' := realLinearChartedSpace L
  have : IsManifold 𝓘(ℝ, D') ∞ M' := realLinearChartedSpace_isManifold L
  have hTo : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, D') ∞ (id : M' → M') :=
    contMDiff_id_to_realLinearChartedSpace L
  have hFrom : ContMDiff 𝓘(ℝ, D') 𝓘(ℝ, D) ∞ (id : M' → M') :=
    contMDiff_id_from_realLinearChartedSpace L
  have hS'' : ContMDiff (𝓡 m) 𝓘(ℝ, D') ∞ s' := hTo.comp hS'
  have hSInj : Injective s' := fun _ _ h => hsInj (congrArg Subtype.val h)
  let j : M' → M := Subtype.val
  have hJbase : ContMDiff 𝓘(ℝ, D) I ∞ j := boundarylessInterior_contMDiff_inclusion I
  have hJ : ContMDiff 𝓘(ℝ, D') I ∞ j := hJbase.comp hFrom
  have hJder (q : M') : mfderiv 𝓘(ℝ, D') I j q = (L.symm : D' →L[ℝ] D) := by
    change mfderiv 𝓘(ℝ, D') I (j ∘ id) q = _
    rw [mfderiv_comp q ((hJbase q).mdifferentiableAt (by simp)) ((hFrom q).mdifferentiableAt (by simp))]
    change (mfderiv 𝓘(ℝ, D) I Subtype.val q : D →L[ℝ] D).comp
      (mfderiv 𝓘(ℝ, D') 𝓘(ℝ, D) (id : M' → M') q) = (L.symm : D' →L[ℝ] D)
    rw [boundarylessInterior_mfderiv_inclusion I q, mfderiv_id_from_realLinearChartedSpace L q]
    ext u
    rfl
  have hSImm (z : sphere (0 : A) 1) : Injective (mfderiv (𝓡 m) 𝓘(ℝ, D') s' z) := by
    have h := hsImm z
    change Injective (mfderiv (𝓡 m) I (j ∘ s') z) at h
    rw [mfderiv_comp z ((hJ (s' z)).mdifferentiableAt (by simp)) ((hS'' z).mdifferentiableAt (by simp))] at h
    intro v w hvw
    exact h (congrArg (mfderiv 𝓘(ℝ, D') I j (s' z)) hvw)
  let e' : M' → F := e ∘ j
  have he' : ContMDiff 𝓘(ℝ, D') 𝓘(ℝ, F) ∞ e' := he.comp hJ
  have heDer (q : M') : mvfderiv 𝓘(ℝ, D') e' q =
      (mvfderiv I e (j q)).comp (L.symm : D' →L[ℝ] D) := by
    change mvfderiv 𝓘(ℝ, D') (e ∘ j) q = _
    rw [mvfderiv_comp q ((he (j q)).mdifferentiableAt (by simp)) ((hJ q).mdifferentiableAt (by simp)), hJder q]
    rfl
  have he'Inj (q : M') : Injective (mvfderiv 𝓘(ℝ, D') e' q) := by
    rw [heDer]
    exact (heInj (j q)).comp L.symm.injective
  have hSpan' (z : sphere (0 : A) 1) : Submodule.span ℝ (range (b z)) =
      (mvfderiv 𝓘(ℝ, D') e' (s' z)).toLinearMap.range ⊓
      (mvfderiv (𝓡 m) (e' ∘ s') z).toLinearMap.rangeᗮ := by
    have hRange (q : M') : (mvfderiv 𝓘(ℝ, D') e' q).toLinearMap.range =
        (mvfderiv I e (j q)).toLinearMap.range := by
      rw [heDer]
      exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr L.symm.surjective)
    rw [hRange]
    exact hSpan z
  obtain ⟨R, hR, v, hv, hv0, hvSmooth, hvSymm⟩ :=
    sphereEmbedding_exists_framed_normal_tube_of_normal_frame
      (show m + r = Fintype.card (Fin (m + r)) by simp) p hS'' hSInj hSImm he' he'Inj b hb hSpan'
  let j' := M'.openPartialHomeomorphSubtypeCoe ⟨s' p⟩
  let tube := v.trans j'
  have hSource : tube.source = v.source := by
    rw [OpenPartialHomeomorph.trans_source, Opens.openPartialHomeomorphSubtypeCoe_source, preimage_univ, inter_univ]
  have hTarget : tube.target ⊆ j'.target := by rw [OpenPartialHomeomorph.trans_target]; exact inter_subset_left
  have hJSymm : ContMDiffOn I 𝓘(ℝ, D') ∞ j'.symm j'.target :=
    hTo.comp_contMDiffOn (boundarylessInterior_contMDiffOn_inclusion_symm I ⟨s' p⟩)
  refine ⟨R, hR, tube, hSource.trans hv, ?_, ?_, ?_, ?_⟩
  · intro z
    change (v (z, 0)).val = s z
    rw [hv0]
    rfl
  · intro z hz
    have hz' := hTarget hz
    change z ∈ (M'.openPartialHomeomorphSubtypeCoe ⟨s' p⟩).target at hz'
    rwa [Opens.openPartialHomeomorphSubtypeCoe_target] at hz'
  · rw [hSource]
    exact hJ.comp_contMDiffOn hvSmooth
  · change ContMDiffOn I ((𝓡 m).prod 𝓘(ℝ, Euc r)) ∞ (v.symm ∘ j'.symm) tube.target
    exact hvSymm.comp (hJSymm.mono hTarget) (fun y hy => hy.2)

set_option maxHeartbeats 7200000 in
/-- A circle map in a compact positively oriented smooth manifold
with a full boundary collar has a homotopic smooth framed tube
representative in the interior. -/
theorem exists_interior_framed_circle_tube_of_oriented_collar
    {r : ℕ} (hr : 1 < r)
    (J : ModelWithCorners ℝ (Euc (r + 1)) H) [IsManifold J ∞ M] [CompactSpace M] [T2Space M]
    (hOriented : PositiveJacobianAtlas J M)
    {B : Type*} [TopologicalSpace B] [CompactSpace B]
    (U : Opens M) (E : (B × Set.Ico (0 : ℝ) 1) ≃ₜ U)
    (hBoundary : J.boundary M ⊆ U)
    (hPositive : ∀ b t, 0 < t.val → (E (b, t)).val ∈ J.interior M)
    (f : C(Circle, M)) :
    ∃ (g : C(Circle, M)), f.Homotopic g ∧
      ∃ R > 0, ∃ tube : OpenPartialHomeomorph (Circle × Euc r) M,
        tube.source = univ ×ˢ ball (0 : Euc r) R ∧ (∀ z, tube (z, 0) = g z) ∧
        tube.target ⊆ J.interior M ∧
        ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, Euc r)) J ∞ tube tube.source ∧
        ContMDiffOn J ((𝓡 1).prod 𝓘(ℝ, Euc r)) ∞ tube.symm tube.target := by
  letI : Nonempty M := ⟨f 1⟩
  have hb : (J.interior M)ᶜ ⊆ U := (J.compl_interior (M := M)) ▸ hBoundary
  obtain ⟨t, ht, hInt⟩ := exists_homotopy_push_full_boundary_collar (J.interior M) U E hb hPositive
  letI : Nonempty (manifoldInteriorOpen J (M := M)) := ⟨⟨t (f 1), hInt (f 1)⟩⟩
  have hDim : 2 * finrank ℝ (Euc 1) < finrank ℝ (Euc (r + 1)) := by
    simpa only [Euc, finrank_euclideanSpace_fin, mul_one] using (show 2 < r + 1 by omega)
  obtain ⟨g, hg, hgEmb, hgImm, H, hInside⟩ :=
    exists_interior_immersed_embedding_homotopic J (t.comp f) (fun x => hInt (f x)) hDim
  have hRel : f.Homotopic g := (by simpa using ht.comp (ContinuousMap.Homotopic.refl f) :
    f.Homotopic (t.comp f)).trans ⟨H⟩
  have hgInt (x : Circle) : g x ∈ J.interior M := H.apply_one x ▸ hInside (1, x)
  obtain ⟨k, j, hj, _, hImm⟩ := exists_embedding_euclidean_of_compact (I := J) (M := M)
  obtain ⟨b, hb', hbSpan⟩ := exists_oriented_circle_projected_normal_frame hOriented hr rfl hg hgImm hj hImm
  refine ⟨g, hRel, ?_⟩
  exact interiorSphere_exists_framed_tube_from_projected_normal_frame J
    (by simp [Euc]; omega) (1 : Circle) g hgInt hg hgEmb.injective hgImm hj hImm b hb' hbSpan

end

end Uniruledness.AbelianCover
