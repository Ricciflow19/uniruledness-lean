import Uniruledness.AbelianCover.OrientedProjectedTangentLoop
import Uniruledness.AbelianCover.CircleUnitComplementFrame
import Uniruledness.AbelianCover.SphereImmersionProjectedNormalFrame

/-! A circle immersed in a positively oriented real manifold has a
continuous orthonormal frame of its projected normal bundle. -/

namespace Uniruledness.AbelianCover

open Bundle Function Metric Module Set Submodule Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev T := AddCircle (1 : ℝ)
private abbrev Q := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)

local instance : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

variable {n : ℕ} {H M F : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {J : ModelWithCorners ℝ (Euc n) H} [IsManifold J ∞ M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A positively oriented tangent bundle pulled back to a circle has
a continuous orthonormal frame in any smooth Euclidean immersion. -/
theorem exists_oriented_circle_tangent_frame
    (hOriented : PositiveJacobianAtlas J M) (hn : 1 < n)
    {e : M → F} (he : ContMDiff J 𝓘(ℝ, F) ∞ e)
    (heInj : ∀ y, Injective (mfderiv J 𝓘(ℝ, F) e y)) (γ : C(T, M)) :
    ∃ A : C(T, Euc n →L[ℝ] F), (∀ t, Isometry (A t)) ∧
      ∀ t, (A t).toLinearMap.range = (mvfderiv J e (γ t)).toLinearMap.range := by
  let S (t : T) := (mvfderiv J e (γ t)).toLinearMap.range
  let P : C(T, F →L[ℝ] F) := ⟨fun t => (S t).starProjection,
    (contMDiff_starProjection_mfderiv_range_of_immersion he heInj).continuous.comp γ.continuous⟩
  have hP (t : T) (w : F) : P t (P t w) = P t w :=
    DFunLike.congr_fun (S t).isIdempotentElem_starProjection w
  have hR (t : T) : (P t).range = S t := Submodule.range_starProjection _
  have hRank (t : T) : finrank ℝ (P t).range = n := by
    rw [hR]
    exact (LinearEquiv.ofInjective (mvfderiv J e (γ t)).toLinearMap (heInj (γ t))).finrank_eq.symm.trans
      (show finrank ℝ (Euc n) = n from finrank_euclideanSpace_fin)
  have hClosed : (γ.comp unitIntervalCircle) 0 = (γ.comp unitIntervalCircle) 1 :=
    congrArg γ (unitIntervalCircle_zero.trans unitIntervalCircle_one.symm)
  have hOrientation (b : C(I, Euc n →L[ℝ] F)) (hb : ∀ t, Isometry (b t))
      (hB : ∀ t, (b t).toLinearMap.range = (P (unitIntervalCircle t)).range)
      (R : Euc n →L[ℝ] Euc n) (heq : (b 1).comp R = b 0) : 0 < R.toLinearMap.det :=
    projected_tangent_frame_endpoint_det_pos_of_positive_atlas hOriented he heInj
      (γ.comp unitIntervalCircle) hClosed b (fun t => (hb t).injective)
      (fun t => (hB t).trans (hR _)) R heq
  obtain ⟨A, hA, hAr⟩ := exists_isometric_projection_frame_on_circle P hP n hn hRank hOrientation
  exact ⟨A, hA, fun t => (hAr t).trans (hR t)⟩

set_option maxHeartbeats 6500000 in
/-- The projected normal bundle of an immersed circle in a
positively oriented smooth manifold admits an orthonormal frame. -/
theorem exists_oriented_circle_projected_normal_frame
    (hOrient : PositiveJacobianAtlas J M) {r : ℕ} (hr : 1 < r) (hRank : n = r + 1)
    {s : Circle → M} (hs : ContMDiff (𝓡 1) J ∞ s)
    (hsInj : ∀ z, Injective (mfderiv (𝓡 1) J s z))
    {e : M → F} (he : ContMDiff J 𝓘(ℝ, F) ∞ e)
    (heInj : ∀ y, Injective (mfderiv J 𝓘(ℝ, F) e y)) :
    ∃ b : C(Circle, Fin r → F), (∀ z, Orthonormal ℝ (b z)) ∧ ∀ z,
      Submodule.span ℝ (range (b z)) =
        (mvfderiv J e (s z)).toLinearMap.range ⊓
        (mvfderiv (𝓡 1) (e ∘ s) z).toLinearMap.rangeᗮ := by
  let p : Circle := 1
  let G (y : M) : TangentSpace J y →ₗ[ℝ] F := (mvfderiv J e y).toLinearMap
  have hG : Continuous (fun v : TangentBundle J M => G v.proj v.2) :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.comp
      (he.continuous_tangentMap (by simp : (1 : ℕ∞ω) ≤ ∞)))
  let L := sphereProjectedDifferential (m := 1) p s G
  have hL : Continuous L := continuous_sphereProjectedDifferential (m := 1) p hs G hG
  let k (z : Circle) : F := L z (Complex.I * z.val)
  have hk : Continuous k := hL.clm_apply (continuous_const.mul continuous_subtype_val)
  have hkNe (z : Circle) : k z ≠ 0 := by
    intro hz
    have hMem : Complex.I * z.val ∈ (L z).toLinearMap.ker := hz
    rw [sphereProjectedDifferential_ker (m := 1) p s G z (heInj (s z)) (hsInj z)] at hMem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hMem
    change (a : ℂ) * z.val = Complex.I * z.val at ha
    have ha' := mul_right_cancel₀ (ne_zero_of_mem_unit_sphere z) ha
    have ht := congrArg Complex.im ha'
    simp at ht
  let u (z : Circle) : F := ‖k z‖⁻¹ • k z
  have huNorm (z : Circle) : ‖u z‖ = 1 := by
    rw [show u z = ‖k z‖⁻¹ • k z from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hkNe z))]
  let u' : C(Circle, sphere (0 : F) 1) := ⟨fun z => ⟨u z, mem_sphere_zero_iff_norm.mpr (huNorm z)⟩,
    ((hk.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (hkNe z))).smul hk).subtype_mk _⟩
  have hD (z : Circle) : mvfderiv (𝓡 1) (e ∘ s) z =
      (mvfderiv J e (s z)).comp (mfderiv (𝓡 1) J s z) :=
    mvfderiv_comp z ((he (s z)).mdifferentiableAt (by simp)) ((hs z).mdifferentiableAt (by simp))
  have hK (z : Circle) : (L z).toLinearMap.range = (mvfderiv (𝓡 1) (e ∘ s) z).toLinearMap.range := by
    rw [sphereProjectedDifferential_range (m := 1) p s G z, hD, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.range_comp]
    rfl
  have huIn (z : Circle) : u z ∈ (mvfderiv (𝓡 1) (e ∘ s) z).toLinearMap.range := by
    rw [← hK]
    exact (L z).toLinearMap.range.smul_mem _ (LinearMap.mem_range_self _ _)
  have huAmbient (z : Circle) : u z ∈ (mvfderiv J e (s z)).toLinearMap.range := by
    apply LinearMap.range_comp_le_range (mfderiv (𝓡 1) J s z).toLinearMap (G (s z))
    change u z ∈ ((mvfderiv J e (s z)).comp (mfderiv (𝓡 1) J s z)).toLinearMap.range
    rw [← hD]
    exact huIn z
  have hLine (z : Circle) : (ℝ ∙ u z) = (mvfderiv (𝓡 1) (e ∘ s) z).toLinearMap.range := by
    have hle : (ℝ ∙ u z) ≤ (mvfderiv (𝓡 1) (e ∘ s) z).toLinearMap.range := by
      rw [Submodule.span_le]
      exact singleton_subset_iff.mpr (huIn z)
    apply Submodule.eq_of_le_of_finrank_le hle
    have hInj : Injective (mvfderiv (𝓡 1) (e ∘ s) z) := by rw [hD]; exact (heInj _).comp (hsInj z)
    rw [(LinearEquiv.ofInjective _ hInj).finrank_eq.symm]
    change finrank ℝ (Euc 1) ≤ _
    have huNe : u z ≠ 0 := ne_zero_of_mem_unit_sphere (u' z)
    rw [finrank_euclideanSpace_fin, finrank_span_singleton huNe]
  let mapCircle : C(T, Circle) := ⟨Q, Q.continuous⟩
  let γ : C(T, M) := (⟨s, hs.continuous⟩ : C(Circle, M)).comp mapCircle
  obtain ⟨A, hA, hAr⟩ := exists_oriented_circle_tangent_frame hOrient (by omega) he heInj γ
  obtain ⟨b, hb, hSpan⟩ := circle_frame_cancel_unit_line A hA (u'.comp mapCircle)
    (fun t => (hAr t).symm ▸ huAmbient (Q t)) hr (by rwa [finrank_euclideanSpace_fin])
  let out := b.comp ⟨Q.symm, Q.symm.continuous⟩
  refine ⟨out, fun z => hb (Q.symm z), fun z => ?_⟩
  have h := hSpan (Q.symm z)
  change Submodule.span ℝ (range (out z)) = (A (Q.symm z)).toLinearMap.range ⊓ (ℝ ∙ u (Q (Q.symm z)))ᗮ at h
  rw [hAr (Q.symm z)] at h
  change Submodule.span ℝ (range (out z)) = (mvfderiv J e (s (Q (Q.symm z)))).toLinearMap.range ⊓ _ at h
  rwa [Q.apply_symm_apply, hLine] at h

end

end Uniruledness.AbelianCover
