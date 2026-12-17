import Uniruledness.AbelianCover.FramedSurgeryCompactGluing
import Uniruledness.AbelianCover.OpenOverlapDiffeomorphism

/-! An ambient diffeomorphism that aligns framed tubes
induces a diffeomorphism of the corresponding surgeries. -/

namespace Uniruledness.AbelianCover

open Function Metric Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

universe u

private abbrev Sphere (E : Type u) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev Model (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev G (E : Type u) (n : ℕ) := E × EuclideanSpace ℝ (Fin n)

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]
  [ChartedSpace (G E n) M] [IsManifold (Model (G E n)) ∞ M]

set_option maxHeartbeats 8200000 in
/-- When a diffeomorphism aligns the two framings on the surgery
disk, it induces a surgery diffeomorphism that is the ambient map
on the exterior and the identity on the common handle. -/
theorem exists_diffeomorphic_framed_surgeries_of_aligned_tubes
    (p₀ : Sphere E) (q₀ : Sphere V)
    (T₀ T₁ : OpenPartialHomeomorph (Sphere E × V) M)
    (hT₀ : ContMDiffOn ((𝓡 m).prod (Model V)) (Model (G E n)) ∞ T₀ T₀.source)
    (hT₁ : ContMDiffOn ((𝓡 m).prod (Model V)) (Model (G E n)) ∞ T₁ T₁.source)
    (hTi₀ : ContMDiffOn (Model (G E n)) ((𝓡 m).prod (Model V)) ∞ T₀.symm T₀.target)
    (hTi₁ : ContMDiffOn (Model (G E n)) ((𝓡 m).prod (Model V)) ∞ T₁.symm T₁.target)
    {a c b r₀ r₁ : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b)
    (hb₀ : b < r₀) (hb₁ : b < r₁)
    (hS₀ : T₀.source = univ ×ˢ ball (0 : V) r₀)
    (hS₁ : T₁.source = univ ×ˢ ball (0 : V) r₁)
    (A : M ≃ₘ^∞⟮Model (G E n), Model (G E n)⟯ M)
    (hA : ∀ p v, ‖v‖ ≤ b → A (T₀ (p, v)) = T₁ (p, v)) :
    ∃ (ρ₀ : M → ℝ) (hρ₀ : Continuous ρ₀) (ρ₁ : M → ℝ) (hρ₁ : Continuous ρ₁),
      let U₀ : Opens M := ⟨{x | a < ρ₀ x}, isOpen_lt continuous_const hρ₀⟩
      let U₁ : Opens M := ⟨{x | a < ρ₁ x}, isOpen_lt continuous_const hρ₁⟩
      let D : Opens (E × Sphere V) := ⟨{x | ‖x.1‖ < b}, isOpen_lt continuous_fst.norm continuous_const⟩
      ∃ (e₀ : OpenPartialHomeomorph U₀ D) (e₁ : OpenPartialHomeomorph U₁ D),
        e₀.source = {x | ρ₀ x.1 < b} ∧ e₁.source = {x | ρ₁ x.1 < b} ∧
        e₀.target = {y | a < ‖y.1.1‖} ∧ e₁.target = {y | a < ‖y.1.1‖} ∧
        ρ₀ ⁻¹' Iio b = T₀ '' (univ ×ˢ ball (0 : V) b) ∧
        ρ₁ ⁻¹' Iio b = T₁ '' (univ ×ˢ ball (0 : V) b) ∧
        (∀ x ∈ e₀.source, let z := T₀.symm x.val;
          (e₀ x).val.1 = ρ₀ x.val • z.1.val ∧ (e₀ x).val.2.val = (ρ₀ x.val)⁻¹ • z.2) ∧
        (∀ x ∈ e₁.source, let z := T₁.symm x.val;
          (e₁ x).val.1 = ρ₁ x.val • z.1.val ∧ (e₁ x).val.2.val = (ρ₁ x.val)⁻¹ • z.2) ∧
        letI : ChartedSpace (G E n) D := inferInstanceAs (ChartedSpace (ModelProd E (EuclideanSpace ℝ (Fin n))) D)
        letI := openOverlapChartedSpace (E := G E n) e₀
        letI := openOverlapChartedSpace (E := G E n) e₁
        CompactSpace (OpenOverlapGlue e₀) ∧ T2Space (OpenOverlapGlue e₀) ∧
        CompactSpace (OpenOverlapGlue e₁) ∧ T2Space (OpenOverlapGlue e₁) ∧
        IsManifold (Model (G E n)) ∞ (OpenOverlapGlue e₀) ∧
        IsManifold (Model (G E n)) ∞ (OpenOverlapGlue e₁) ∧
        ∃ B : U₀ ≃ₘ^∞⟮Model (G E n), Model (G E n)⟯ U₁,
          (∀ x, (B x).val = A x.val) ∧
          ∃ C : OpenOverlapGlue e₀ ≃ₘ^∞⟮Model (G E n), Model (G E n)⟯ OpenOverlapGlue e₁,
            (∀ x, C (openOverlapGlueInl e₀ x) = openOverlapGlueInl e₁ (B x)) ∧
            (∀ y, C (openOverlapGlueInr e₀ y) = openOverlapGlueInr e₁ y) := by
  obtain ⟨ρ₀, hρ₀, e₀, hRad₀, heS₀, heT₀, _, heChart₀, _, heSm₀, heSi₀, hC₀, hH₀, hB₀⟩ :=
    exists_framedSurgery_compactHausdorff_with_cutoff (m := m) (n := n) (Model (G E n)) p₀ q₀ T₀
      hT₀ hTi₀ ha hac hcb hb₀ hS₀
  obtain ⟨ρ₁, hρ₁, e₁, hRad₁, heS₁, heT₁, _, heChart₁, _, heSm₁, heSi₁, hC₁, hH₁, hB₁⟩ :=
    exists_framedSurgery_compactHausdorff_with_cutoff (m := m) (n := n) (Model (G E n)) p₀ q₀ T₁
      hT₁ hTi₁ ha hac hcb hb₁ hS₁
  let U₀ : Opens M := ⟨{x | a < ρ₀ x}, isOpen_lt continuous_const hρ₀⟩
  let U₁ : Opens M := ⟨{x | a < ρ₁ x}, isOpen_lt continuous_const hρ₁⟩
  let D : Opens (E × Sphere V) := ⟨{x | ‖x.1‖ < b}, isOpen_lt continuous_fst.norm continuous_const⟩
  have hLow (x : M) : ρ₁ (A x) < b ↔ ρ₀ x < b := by
    change A x ∈ ρ₁ ⁻¹' Iio b ↔ x ∈ ρ₀ ⁻¹' Iio b
    rw [hB₀, hB₁]
    constructor
    · rintro ⟨⟨p, v⟩, hv, hx⟩
      have hv' : ‖v‖ < b := by simpa only [mem_ball, dist_zero_right] using hv.2
      exact ⟨(p, v), hv, A.injective ((hA p v hv'.le).trans hx)⟩
    · rintro ⟨⟨p, v⟩, hv, rfl⟩
      have hv' : ‖v‖ < b := by simpa only [mem_ball, dist_zero_right] using hv.2
      exact ⟨(p, v), hv, (hA p v hv'.le).symm⟩
  have hCoord (x : M) (hx : ρ₀ x < b) :
      ρ₁ (A x) = ρ₀ x ∧ T₁.symm (A x) = T₀.symm x := by
    change x ∈ ρ₀ ⁻¹' Iio b at hx
    rw [hB₀] at hx
    obtain ⟨⟨p, v⟩, hv, rfl⟩ := hx
    have hv' : ‖v‖ < b := by simpa only [mem_ball, dist_zero_right] using hv.2
    have hv₀ : (p, v) ∈ T₀.source := by rw [hS₀]; exact ⟨hv.1, ball_subset_ball hb₀.le hv.2⟩
    have hv₁ : (p, v) ∈ T₁.source := by rw [hS₁]; exact ⟨hv.1, ball_subset_ball hb₁.le hv.2⟩
    rw [hA p v hv'.le, hRad₀ p v hv'.le, hRad₁ p v hv'.le, T₀.left_inv hv₀, T₁.left_inv hv₁]
    exact ⟨rfl, rfl⟩
  have hExt (x : M) : a < ρ₁ (A x) ↔ a < ρ₀ x := by
    by_cases hx : ρ₀ x < b
    · rw [(hCoord x hx).1]
    · have hab := hac.trans hcb
      exact ⟨fun _ => hab.trans_le (not_lt.mp hx),
        fun _ => hab.trans_le (not_lt.mp (fun h => hx ((hLow x).mp h)))⟩
  let B : U₀ ≃ₘ^∞⟮Model (G E n), Model (G E n)⟯ U₁ := {
    toFun := fun x => ⟨A x.val, (hExt x.val).mpr x.property⟩
    invFun := fun x => ⟨A.symm x.val, (hExt (A.symm x.val)).mp (by rw [A.apply_symm_apply]; exact x.property)⟩
    left_inv := fun x => Subtype.ext (A.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (A.apply_symm_apply x.val)
    contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff U₁ _).mp (A.contMDiff.comp contMDiff_subtype_val)
    contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff U₀ _).mp (A.symm.contMDiff.comp contMDiff_subtype_val) }
  let : ChartedSpace (G E n) D := inferInstanceAs (ChartedSpace (ModelProd E (EuclideanSpace ℝ (Fin n))) D)
  let : IsManifold ((Model E).prod (𝓡 n)) ∞ (E × Sphere V) := IsManifold.prod E (Sphere V)
  have hModel : Model (G E n) = (Model E).prod (𝓡 n) := modelWithCornersSelf_prod
  have hD : IsManifold (Model (G E n)) ∞ D := hModel.symm ▸ (inferInstance : IsManifold ((Model E).prod (𝓡 n)) ∞ D)
  let := hD
  have heSm₀' : ContMDiffOn (Model (G E n)) (Model (G E n)) ∞ e₀ e₀.source := hModel.symm ▸ heSm₀
  have heSm₁' : ContMDiffOn (Model (G E n)) (Model (G E n)) ∞ e₁ e₁.source := hModel.symm ▸ heSm₁
  have heSi₀' : ContMDiffOn (Model (G E n)) (Model (G E n)) ∞ e₀.symm e₀.target := hModel.symm ▸ heSi₀
  have heSi₁' : ContMDiffOn (Model (G E n)) (Model (G E n)) ∞ e₁.symm e₁.target := hModel.symm ▸ heSi₁
  have hSrc (x : U₀) : B x ∈ e₁.source ↔ x ∈ e₀.source := by
    rw [heS₀, heS₁]
    exact hLow x.val
  have hMatch (x : U₀) (hx : x ∈ e₀.source) : e₁ (B x) = e₀ x := by
    have hx₁ := (hSrc x).mpr hx
    have hxB : ρ₀ x.val < b := by
      change x ∈ {x | ρ₀ x.val < b}
      rwa [← heS₀]
    have h := hCoord x.val hxB
    have h₀ := heChart₀ x hx
    have h₁ := heChart₁ (B x) hx₁
    have hρ : ρ₁ (B x).val = ρ₀ x.val := h.1
    have hT : T₁.symm (B x).val = T₀.symm x.val := h.2
    apply Subtype.ext
    apply Prod.ext
    · rw [h₁.1, h₀.1, hρ, hT]
    · apply Subtype.ext
      rw [h₁.2, h₀.2, hρ, hT]
  let hM₀ := openOverlapGlue_isManifold e₀ heSm₀' heSi₀'
  let hM₁ := openOverlapGlue_isManifold e₁ heSm₁' heSi₁'
  obtain ⟨C, hCLeft, hCRight⟩ :=
    exists_openOverlapGlue_diffeomorph_of_piece_diffeomorphs e₀ e₁ heSm₀' heSi₀' heSm₁' heSi₁'
      B (Diffeomorph.refl _ _ ∞) hSrc hMatch
  exact ⟨ρ₀, hρ₀, ρ₁, hρ₁, e₀, e₁, heS₀, heS₁, heT₀, heT₁, hB₀, hB₁, heChart₀, heChart₁, hC₀, hH₀, hC₁, hH₁,
    hM₀, hM₁, B, fun _ => rfl, C, hCLeft, hCRight⟩

end

end Uniruledness.AbelianCover
