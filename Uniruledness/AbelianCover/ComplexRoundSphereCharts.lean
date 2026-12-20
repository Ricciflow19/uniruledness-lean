import Mathlib.Topology.Compactification.OnePoint.Sphere
import Uniruledness.AbelianCover.NormalizationWallSphereDiskCharts
import Uniruledness.AbelianCover.RealLinearManifoldModel

/-! Identify the complex compactification with the round two-sphere
using the normalized stereographic chart. The inverse complex affine
coordinate is the antipodal stereographic chart with conjugated
coordinates. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev S₂ := sphere (0 : E3) 1
private abbrev V (p : S₂) := (ℝ ∙ p.val)ᗮ

local instance roundSphereDimension : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Identify the complex plane isometrically with the stereographic
hyperplane of a prescribed pole. -/
def complexSphereHyperplaneCoordinates (p : S₂) : ℂ ≃ₗᵢ[ℝ] V p :=
  ((stdOrthonormalBasis ℝ ℂ).reindex (finCongr Complex.finrank_real_complex)).repr.trans
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2
      (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp p.property]; exact one_ne_zero))).repr.symm

private def roundSphereScaledPlane (p : S₂) (L : ℂ ≃ₗᵢ[ℝ] V p) : ℂ ≃ₜ V p :=
  { toFun := fun z => (2 : ℝ) • L z
    invFun := fun z => L.symm ((1 / 2 : ℝ) • z)
    left_inv := fun z => by
      change L.symm ((1 / 2 : ℝ) • ((2 : ℝ) • L z)) = z
      rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, L.symm_apply_apply]
    right_inv := fun z => by
      change (2 : ℝ) • L (L.symm ((1 / 2 : ℝ) • z)) = z
      rw [L.apply_symm_apply, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    continuous_toFun := L.continuous.const_smul (2 : ℝ)
    continuous_invFun := by
      have h : Continuous (fun z : V p => (1 / 2 : ℝ) • z) := (continuous_id : Continuous (id : V p → V p)).const_smul (1 / 2 : ℝ)
      exact L.symm.continuous.comp h }

/-- A stereographically marked identification of the complex
compactification with the round unit two-sphere. -/
def complexRoundSphereHomeomorph (p : S₂) (L : ℂ ≃ₗᵢ[ℝ] V p) : OnePoint ℂ ≃ₜ S₂ :=
  OnePoint.equivOfIsEmbeddingOfRangeEq p
    ((stereographic (mem_sphere_zero_iff_norm.mp p.property)).symm ∘ roundSphereScaledPlane p L)
    ((isOpenEmbedding_stereographic_symm (mem_sphere_zero_iff_norm.mp p.property)).isEmbedding.comp
      (roundSphereScaledPlane p L).isEmbedding) (by
        rw [range_comp, (roundSphereScaledPlane p L).surjective.range_eq, image_univ]
        exact range_stereographic_symm (mem_sphere_zero_iff_norm.mp p.property) p.property)

@[simp] theorem complexRoundSphereHomeomorph_infty (p : S₂) (L : ℂ ≃ₗᵢ[ℝ] V p) :
    complexRoundSphereHomeomorph p L OnePoint.infty = p := by
  unfold complexRoundSphereHomeomorph
  exact OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty _ _ _ _

/-- The ordinary affine coordinate is the normalized inverse
stereographic chart. -/
theorem complexRoundSphereHomeomorph_coe (p : S₂) (L : ℂ ≃ₗᵢ[ℝ] V p) (z : ℂ) :
    complexRoundSphereHomeomorph p L (z : OnePoint ℂ) =
      stereoInvFun (mem_sphere_zero_iff_norm.mp p.property) ((2 : ℝ) • L z) := by
  unfold complexRoundSphereHomeomorph
  rw [OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe]
  rfl

set_option maxHeartbeats 6500000 in
/-- The explicit normalized stereographic formula, with the
orthogonal coordinate expressed in the ambient Euclidean space. -/
theorem complexRoundSphereHomeomorph_coe_val (p : S₂) (L : ℂ ≃ₗᵢ[ℝ] V p) (z : ℂ) :
    (complexRoundSphereHomeomorph p L (z : OnePoint ℂ)).val =
      (‖z‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • (L z).val + (‖z‖ ^ 2 - 1) • p.val) := by
  rw [complexRoundSphereHomeomorph_coe, stereoInvFun_apply]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), L.norm_map]
  change ((2 * ‖z‖) ^ 2 + 4)⁻¹ •
    ((4 : ℝ) • (2 : ℝ) • (L z).val + ((2 * ‖z‖) ^ 2 - 4) • p.val) = _
  rw [smul_add, smul_add]
  simp only [smul_smul]
  congr 1
  · congr 1
    have h : 0 < ‖z‖ ^ 2 + 1 := by positivity
    field_simp
    ring
  · congr 1
    have h : 0 < ‖z‖ ^ 2 + 1 := by positivity
    field_simp
    ring

private theorem oppositeSpan (p : S₂) : (ℝ ∙ (-p).val) = (ℝ ∙ p.val) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    have he : x = -p.val := hx
    rw [he]
    exact Submodule.neg_mem _ (Submodule.subset_span (mem_singleton _))
  · apply Submodule.span_le.mpr
    intro x hx
    have he : x = p.val := hx
    rw [he]
    have hm : -p.val ∈ (ℝ ∙ (-p).val) := Submodule.subset_span (mem_singleton _)
    exact neg_neg p.val ▸ Submodule.neg_mem _ hm

private def equalSubmoduleIsometry {U W : Submodule ℝ E3} (h : U = W) : U ≃ₗᵢ[ℝ] W := by
  subst W
  exact LinearIsometryEquiv.refl ℝ U

private theorem equalSubmoduleIsometry_val {U W : Submodule ℝ E3} (h : U = W) (x : U) :
    (equalSubmoduleIsometry h x).val = x.val := by subst W; rfl

/-- Keep the ambient equatorial coordinates when the pole is
replaced by its antipode. -/
def complexSphereOppositeCoordinates (p : S₂) (L : ℂ ≃ₗᵢ[ℝ] V p) : ℂ ≃ₗᵢ[ℝ] V (-p) :=
  L.trans (equalSubmoduleIsometry (congrArg Submodule.orthogonal (oppositeSpan p).symm))

@[simp] theorem complexSphereOppositeCoordinates_val (p : S₂) (L : ℂ ≃ₗᵢ[ℝ] V p) (z : ℂ) :
    (complexSphereOppositeCoordinates p L z).val = (L z).val :=
  equalSubmoduleIsometry_val _ _

private theorem complex_inv_norm_smul_conj (z : ℂ) :
    z⁻¹ = (‖z‖ ^ 2)⁻¹ • Complex.conjCLE z := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.real_smul, Complex.conjCLE_apply]
  exact mul_comm _ _

set_option maxHeartbeats 9000000 in
/-- The inverse affine chart is exactly the ordinary stereographic
chart from the opposite pole after complex conjugation. -/
theorem complexRoundSphereHomeomorph_inverseAffine (p : S₂) (L : ℂ ≃ₗᵢ[ℝ] V p) (z : ℂ) :
    complexRoundSphereHomeomorph p L (complexSphereInverseAffineChart z) =
      complexRoundSphereHomeomorph (-p) (complexSphereOppositeCoordinates p L)
        ((Complex.conjCLE z : ℂ) : OnePoint ℂ) := by
  rw [complexSphereInverseAffineChart_apply]
  by_cases hz : z = 0
  · rw [ite_eq_left hz, complexRoundSphereHomeomorph_infty, hz, map_zero]
    apply Subtype.ext
    rw [complexRoundSphereHomeomorph_coe_val, map_zero]
    simp
  rw [ite_eq_right hz]
  apply Subtype.ext
  rw [complexRoundSphereHomeomorph_coe_val, complexRoundSphereHomeomorph_coe_val,
    complexSphereOppositeCoordinates_val, Complex.conjCLE_apply, Complex.norm_conj, norm_inv]
  rw [complex_inv_norm_smul_conj, LinearIsometryEquiv.map_smul]
  change (‖z‖⁻¹ ^ 2 + 1)⁻¹ •
      ((2 : ℝ) • (‖z‖ ^ 2)⁻¹ • (L ((starRingEnd ℂ) z)).val +
        (‖z‖⁻¹ ^ 2 - 1) • p.val) =
    (‖z‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • (L ((starRingEnd ℂ) z)).val +
      (‖z‖ ^ 2 - 1) • -p.val)
  rw [smul_add, smul_add, smul_neg, ← neg_smul]
  simp only [smul_smul]
  have hZ : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hP : 0 < ‖z‖ ^ 2 + 1 := by positivity
  have hQ : 0 < ‖z‖⁻¹ ^ 2 + 1 := by positivity
  congr 1
  · congr 1
    field_simp
    ring
  · congr 1
    field_simp
    ring

set_option maxHeartbeats 7000000 in
/-- The ordinary affine parametrization is a smooth local
diffeomorphism into the native round sphere manifold. -/
theorem complexRoundSphereHomeomorph_affine_localDiffeomorph
    (p : S₂) (L : ℂ ≃ₗᵢ[ℝ] V p) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞
      (fun z : ℂ => complexRoundSphereHomeomorph p L (z : OnePoint ℂ)) := by
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
    (v := p.val) (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp p.property]; exact one_ne_zero))).repr
  let B : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ E2 :=
    { toEquiv := ((roundSphereScaledPlane p L).trans U.toHomeomorph).toEquiv
      contMDiff_toFun := by
        change ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z : ℂ => U ((2 : ℝ) • L z))
        exact (U.toContinuousLinearEquiv.contDiff.comp
          ((contDiff_const (c := (2 : ℝ))).smul L.toContinuousLinearEquiv.contDiff)).contMDiff
      contMDiff_invFun := by
        change ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun z : E2 => L.symm ((1 / 2 : ℝ) • U.symm z))
        exact (L.symm.toContinuousLinearEquiv.contDiff.comp
          ((contDiff_const (c := (1 / 2 : ℝ))).smul U.symm.toContinuousLinearEquiv.contDiff)).contMDiff }
  let C₀ := chartAt E2 (-p)
  have hC₀ : C₀ = stereographic' 2 p := by
    change stereographic' 2 (-(-p)) = _
    rw [neg_neg]
  let C : PartialDiffeomorph (𝓡 2) (𝓡 2) S₂ E2 ∞ :=
    { toPartialEquiv := C₀.toPartialEquiv
      open_source := C₀.open_source
      open_target := C₀.open_target
      contMDiffOn_toFun := contMDiffOn_chart
      contMDiffOn_invFun := contMDiffOn_chart_symm }
  have hTarget : C.target = univ := by
    change C₀.target = univ
    rw [hC₀, stereographic'_target]
  have hEq : (fun z : ℂ => complexRoundSphereHomeomorph p L (z : OnePoint ℂ)) =
      C.symm ∘ B := by
    funext z
    rw [complexRoundSphereHomeomorph_coe]
    change _ = C₀.symm (U ((2 : ℝ) • L z))
    rw [hC₀]
    change _ = (stereographic (mem_sphere_zero_iff_norm.mp p.property)).symm
      (U.symm (U ((2 : ℝ) • L z)))
    rw [U.symm_apply_apply]
    rfl
  rw [hEq]
  intro z
  have hSource : B z ∈ C.symm.source := by
    change B z ∈ C.target
    rw [hTarget]
    exact mem_univ _
  exact (B.isLocalDiffeomorph z).comp _ _ (C.symm.isLocalDiffeomorphAt _ _ _ hSource)

/-- The inverse affine parametrization is also a local
diffeomorphism, using the antipodal stereographic chart. -/
theorem complexRoundSphereHomeomorph_inverseAffine_localDiffeomorph
    (p : S₂) (L : ℂ ≃ₗᵢ[ℝ] V p) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞
      (fun z => complexRoundSphereHomeomorph p L (complexSphereInverseAffineChart z)) := by
  let C : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toEquiv := Complex.conjCLE.toEquiv
      contMDiff_toFun := Complex.conjCLE.contDiff.contMDiff
      contMDiff_invFun := Complex.conjCLE.symm.contDiff.contMDiff }
  have hEq : (fun z => complexRoundSphereHomeomorph p L (complexSphereInverseAffineChart z)) =
      (fun z : ℂ => complexRoundSphereHomeomorph (-p) (complexSphereOppositeCoordinates p L)
        (z : OnePoint ℂ)) ∘ C := funext (complexRoundSphereHomeomorph_inverseAffine p L)
  rw [hEq]
  intro z
  exact (C.isLocalDiffeomorph z).comp _ _
    (complexRoundSphereHomeomorph_affine_localDiffeomorph (-p) (complexSphereOppositeCoordinates p L) (C z))

end

end Uniruledness.AbelianCover
