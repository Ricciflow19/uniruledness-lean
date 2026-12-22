import Uniruledness.AbelianCover.OnePointSphereSubbundleFrame
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The differential of a two-sphere has a canonical stabilized
tangent framing: its radial kernel is paired with one extra line.
Inside a framed ambient projection model this yields a continuous
normal framing. -/

namespace Uniruledness.AbelianCover

open Function InnerProductSpace Metric Set Submodule
open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev CpxSphere := OnePoint ℂ
private abbrev Domain := EuclideanSpace ℝ (Fin 3)
private abbrev Stable (E : Type*) := WithLp 2 (E × ℝ)

private def stableAxis : Stable E := WithLp.toLp 2 (0, 1)

private def stableLift : E →ₗ[ℝ] Stable E :=
  (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toLinearMap.comp (LinearMap.inl ℝ E ℝ)

private def stableFst : Stable E →ₗ[ℝ] E :=
  (LinearMap.fst ℝ E ℝ).comp (WithLp.linearEquiv 2 ℝ (E × ℝ)).toLinearMap

private def stableSnd : Stable E →ₗ[ℝ] ℝ :=
  (LinearMap.snd ℝ E ℝ).comp (WithLp.linearEquiv 2 ℝ (E × ℝ)).toLinearMap

private theorem stableFst_continuous : Continuous (stableFst (E := E)) :=
  continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E ℝ)

private def stableFrame {n : ℕ} (f : Fin n → E) : Fin (n + 1) → Stable E :=
  Fin.cons stableAxis (stableLift ∘ f)

private theorem stableFrame_orthonormal {n : ℕ} {v : Fin n → E} (hv : Orthonormal ℝ v) :
    Orthonormal ℝ (stableFrame v) := by
  rw [orthonormal_iff_ite] at hv ⊢
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · change ⟪(0 : E), 0⟫_ℝ + ⟪(1 : ℝ), 1⟫_ℝ = if (0 : Fin (n + 1)) = 0 then 1 else 0
      simp
    · change ⟪(0 : E), v j⟫_ℝ + ⟪(1 : ℝ), 0⟫_ℝ = if (0 : Fin (n + 1)) = j.succ then 1 else 0
      simp [Ne.symm (Fin.succ_ne_zero j)]
  · refine Fin.cases ?_ (fun j => ?_) j
    · change ⟪v i, (0 : E)⟫_ℝ + ⟪(0 : ℝ), 1⟫_ℝ = if i.succ = (0 : Fin (n + 1)) then 1 else 0
      simp
    · change ⟪v i, v j⟫_ℝ + ⟪(0 : ℝ), 0⟫_ℝ = if i.succ = j.succ then 1 else 0
      simp [hv]

private theorem stableFrame_span {n : ℕ} (f : Fin n → E) :
    Submodule.span ℝ (range (stableFrame f)) =
      (ℝ ∙ stableAxis) ⊔ (Submodule.span ℝ (range f)).map stableLift := by
  rw [stableFrame, Fin.range_cons, Submodule.span_insert, range_comp, ← Submodule.map_span]

private theorem stableFst_span_stableFrame {n : ℕ} (f : Fin n → E) :
    (Submodule.span ℝ (range (stableFrame f))).map stableFst = Submodule.span ℝ (range f) := by
  rw [stableFrame_span, Submodule.map_sup, Submodule.map_span, image_singleton,
    ← Submodule.map_comp]
  have hComp : stableFst.comp (stableLift (E := E)) = LinearMap.id := by ext; rfl
  rw [hComp, Submodule.map_id]
  change (ℝ ∙ (0 : E)) ⊔ Submodule.span ℝ (range f) = _
  simp

private def stableDifferential (A : Domain →L[ℝ] E) (u : sphere (0 : Domain) 1) :
    Domain →ₗ[ℝ] Stable E :=
  (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toLinearMap.comp
    (A.toLinearMap.prod (innerSL ℝ u.val).toLinearMap)

private theorem stableDifferential_injective (A : Domain →L[ℝ] E) (u : sphere (0 : Domain) 1)
    (hKer : A.toLinearMap.ker = (ℝ ∙ u.val)) : Injective (stableDifferential A u) := by
  apply LinearMap.ker_eq_bot.mp
  refine le_antisymm ?_ bot_le
  intro x hx
  have hZero : stableDifferential A u x = 0 := hx
  have ha : A x = 0 := congrArg (stableFst (E := E)) hZero
  have hi : ⟪u.val, x⟫_ℝ = 0 := congrArg (stableSnd (E := E)) hZero
  have hxu : x ∈ (ℝ ∙ u.val) := hKer ▸ show x ∈ A.toLinearMap.ker from ha
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hxu
  rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow, mul_one] at hi
  simp [hi]

private theorem stableDifferential_axis (A : Domain →L[ℝ] E) (u : sphere (0 : Domain) 1)
    (hKer : A.toLinearMap.ker = (ℝ ∙ u.val)) :
    stableDifferential A u u.val = stableAxis := by
  have hA : A u.val = 0 := by
    change u.val ∈ A.toLinearMap.ker
    rw [hKer]
    exact mem_span_singleton_self _
  change WithLp.toLp 2 (A u.val, ⟪u.val, u.val⟫_ℝ) = WithLp.toLp 2 ((0 : E), 1)
  rw [hA, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow]

set_option maxHeartbeats 6000000 in
/-- A parameterized two-sphere tangent differential with radial kernel
has a continuously framed orthogonal normal complement whenever its
ambient projection range is framed and the normal rank is at least
three. -/
theorem onePointComplex_sphere_differential_normal_has_frame
    {r : ℕ} (hr : 3 ≤ r)
    (F : C(CpxSphere, Fin (r + 2) → E)) (hF : ∀ z, Orthonormal ℝ (F z))
    (u : C(CpxSphere, sphere (0 : Domain) 1)) (A : C(CpxSphere, Domain →L[ℝ] E))
    (hKer : ∀ z, (A z).toLinearMap.ker = (ℝ ∙ (u z).val))
    (hRange : ∀ z, (A z).toLinearMap.range ≤ Submodule.span ℝ (range (F z))) :
    ∃ G : C(CpxSphere, Fin r → E), (∀ z, Orthonormal ℝ (G z)) ∧
      ∀ z, Submodule.span ℝ (range (G z)) =
        Submodule.span ℝ (range (F z)) ⊓ ((A z).toLinearMap.range)ᗮ := by
  let B (z : CpxSphere) := stableDifferential (A z) (u z)
  let basis := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let raw (z : CpxSphere) (j : Fin 3) := B z (basis j)
  have hRaw : Continuous raw := by
    apply continuous_pi
    intro j
    change Continuous (fun z => WithLp.toLp 2 (A z (basis j), ⟪(u z).val, basis j⟫_ℝ))
    exact (WithLp.prod_continuous_toLp 2 E ℝ).comp
      ((A.continuous.clm_apply continuous_const).prodMk
        ((continuous_subtype_val.comp u.continuous).inner continuous_const))
  have hLI (z : CpxSphere) : LinearIndependent ℝ (raw z) :=
    basis.linearIndependent.map' (B z)
      (LinearMap.ker_eq_bot.mpr (stableDifferential_injective (A z) (u z) (hKer z)))
  let U : C(CpxSphere, Fin 3 → Stable E) :=
    ⟨fun z => gramNormalizeFrame (raw z), continuous_gramNormalizeFrame hRaw hLI⟩
  have hURange (z : CpxSphere) : Submodule.span ℝ (range (U z)) = (B z).range := by
    change Submodule.span ℝ (range (gramNormalizeFrame (raw z))) = _
    rw [gramNormalizeFrame_span (hLI z)]
    change Submodule.span ℝ (range (B z ∘ basis)) = _
    rw [range_comp, ← Submodule.map_span, basis.span_eq, Submodule.map_top]
  let stableF : C(CpxSphere, Fin (r + 3) → Stable E) :=
    ⟨fun z => stableFrame (F z), continuous_pi fun j => Fin.cases
      continuous_const (fun k => (WithLp.prod_continuous_toLp 2 E ℝ).comp
        ((continuous_pi_iff.mp F.continuous k).prodMk continuous_const)) j⟩
  have hBRange (z : CpxSphere) : (B z).range ≤ Submodule.span ℝ (range (stableF z)) := by
    rintro _ ⟨v, rfl⟩
    rw [show (stableF z) = stableFrame (F z) from rfl, stableFrame_span]
    apply Submodule.mem_sup.mpr
    refine ⟨⟪(u z).val, v⟫_ℝ • stableAxis, Submodule.smul_mem _ _ (mem_span_singleton_self _),
      stableLift (A z v), ⟨A z v, hRange z ⟨v, rfl⟩, rfl⟩, ?_⟩
    apply WithLp.ofLp_injective
    rw [WithLp.ofLp_add, WithLp.ofLp_smul]
    change (⟪(u z).val, v⟫_ℝ • ((0 : E), (1 : ℝ))) + (A z v, (0 : ℝ)) =
      (A z v, ⟪(u z).val, v⟫_ℝ)
    simp
  obtain ⟨M, hM, hMSpan⟩ := onePointComplex_framed_subbundle_remove_orthonormal_sections
    hr stableF (fun z => stableFrame_orthonormal (hF z)) U (fun z => gramNormalizeFrame_orthonormal (hLI z))
    (fun z j => hBRange z ((hURange z) ▸ Submodule.subset_span (mem_range_self j)))
  have hSpan (z : CpxSphere) :
      Submodule.span ℝ (range (M z)) = Submodule.span ℝ (range (stableF z)) ⊓ (B z).rangeᗮ := by
    rw [hMSpan, hURange]
  have hSnd (z : CpxSphere) (j : Fin r) : stableSnd (M z j) = 0 := by
    have hAxis : stableAxis ∈ (B z).range :=
      ⟨(u z).val, stableDifferential_axis (A z) (u z) (hKer z)⟩
    have hh : M z j ∈ (B z).rangeᗮ :=
      (show M z j ∈ Submodule.span ℝ (range (stableF z)) ⊓ (B z).rangeᗮ from
        (hSpan z) ▸ Submodule.subset_span (mem_range_self j)).2
    have h := inner_right_of_mem_orthogonal hAxis hh
    simpa [stableAxis, stableSnd] using h
  let G : C(CpxSphere, Fin r → E) :=
    ⟨fun z j => stableFst (M z j), continuous_pi fun j =>
      stableFst_continuous.comp (continuous_pi_iff.mp M.continuous j)⟩
  refine ⟨G, fun z => ?_, fun z => ?_⟩
  · have hh := (orthonormal_iff_ite.mp (hM z))
    apply orthonormal_iff_ite.mpr
    intro i j
    have he := hh i j
    change ⟪stableFst (M z i), stableFst (M z j)⟫_ℝ +
      ⟪stableSnd (M z i), stableSnd (M z j)⟫_ℝ = _ at he
    rwa [hSnd z i, inner_zero_left, add_zero] at he
  · change Submodule.span ℝ (range (stableFst ∘ M z)) = _
    rw [range_comp, ← Submodule.map_span, hSpan]
    ext w
    constructor
    · rintro ⟨p, ⟨hp, hn⟩, rfl⟩
      have hFst : stableFst p ∈ (Submodule.span ℝ (range (stableFrame (F z)))).map stableFst :=
        ⟨p, hp, rfl⟩
      rw [stableFst_span_stableFrame] at hFst
      have hs : stableSnd p = 0 := by
        have hAxis : stableAxis ∈ (B z).range :=
          ⟨(u z).val, stableDifferential_axis (A z) (u z) (hKer z)⟩
        simpa [stableAxis, stableSnd] using inner_right_of_mem_orthogonal hAxis hn
      refine ⟨hFst, ?_⟩
      apply ((A z).toLinearMap.range.mem_orthogonal (stableFst p)).mpr
      rintro _ ⟨v, rfl⟩
      have h := inner_right_of_mem_orthogonal (show B z v ∈ (B z).range from ⟨v, rfl⟩) hn
      change ⟪A z v, stableFst p⟫_ℝ + ⟪⟪(u z).val, v⟫_ℝ, stableSnd p⟫_ℝ = 0 at h
      change ⟪A z v, stableFst p⟫_ℝ = 0
      simpa only [hs, inner_zero_right, add_zero] using h
    · rintro ⟨hw, hn⟩
      refine ⟨stableLift w, ⟨?_, ?_⟩, rfl⟩
      · rw [show stableF z = stableFrame (F z) from rfl, stableFrame_span]
        have hm : stableLift w ∈ (Submodule.span ℝ (range (F z))).map stableLift := ⟨w, hw, rfl⟩
        exact (show (Submodule.span ℝ (range (F z))).map stableLift ≤ _ from le_sup_right) hm
      · apply ((B z).range.mem_orthogonal (stableLift w)).mpr
        rintro _ ⟨v, rfl⟩
        change ⟪A z v, w⟫_ℝ + ⟪⟪(u z).val, v⟫_ℝ, (0 : ℝ)⟫_ℝ = 0
        simpa only [inner_zero_right, add_zero] using
          inner_right_of_mem_orthogonal (show A z v ∈ (A z).toLinearMap.range from ⟨v, rfl⟩) hn

end

end Uniruledness.AbelianCover
