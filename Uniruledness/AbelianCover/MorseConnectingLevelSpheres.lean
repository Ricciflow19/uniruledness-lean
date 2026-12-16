import Uniruledness.AbelianCover.GradientOrbitLimitTransport
import Uniruledness.AbelianCover.MorseFlowLocalLevelSpheres
import Uniruledness.AbelianCover.MorseFlowOrbitMeetsLocalSphere

/-! The unstable sphere of a lower Morse critical point and
the stable sphere of an upper Morse critical point can be
compared in one intervening regular level. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {F M E₁ V₁ E₂ V₂ : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 6000000 in
/-- For two Morse charts joined by a regular band, the positive
sphere at the lower point and the negative sphere at the upper
point can be transported by the same flow into any intermediate
level. Their intersection consists exactly of the points
on trajectories with the two specified limiting critical
points. -/
theorem exists_morse_connecting_level_spheres
    (f : M → ℝ) (hf : ContMDiff (Model F) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model F) x)
    (hW : ContMDiff (Model F) ((Model F).prod (Model F)) ∞ (fun x => TotalSpace.mk' F x (W x)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model F).prod R) (Model F) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model F) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model F) R f x (W x))
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    {p q : M} {b : ℝ} (hpb : f p < b) (hbq : b < f q)
    (hBetween : ∀ x, f x ∈ Ioo (f p) (f q) → (0 : ℝ) < mfderiv (Model F) R f x (W x))
    (c₁ : OpenPartialHomeomorph M (E₁ × V₁)) (c₂ : OpenPartialHomeomorph M (E₂ × V₂))
    (hc₁ : ContMDiffOn (Model F) (Model (E₁ × V₁)) ∞ c₁ c₁.source)
    (hc₂ : ContMDiffOn (Model F) (Model (E₂ × V₂)) ∞ c₂ c₂.source)
    (hci₁ : ContMDiffOn (Model (E₁ × V₁)) (Model F) ∞ c₁.symm c₁.target)
    (hci₂ : ContMDiffOn (Model (E₂ × V₂)) (Model F) ∞ c₂.symm c₂.target)
    (hp : p ∈ c₁.source) (hq : q ∈ c₂.source) (h₀₁ : c₁ p = 0) (h₀₂ : c₂ q = 0)
    (hQ₁ : ∀ x ∈ c₁.source, f x = f p + quadraticMorseFunction (c₁ x))
    (hQ₂ : ∀ x ∈ c₂.source, f x = f q + quadraticMorseFunction (c₂ x))
    {U₁ U₂ : Set M} (hU₁ : IsOpen U₁) (hpU : p ∈ U₁) (hUS₁ : U₁ ⊆ c₁.source)
    (hU₂ : IsOpen U₂) (hqU : q ∈ U₂) (hUS₂ : U₂ ⊆ c₂.source)
    (hModel₁ : ∀ z : E₁ × V₁, ∀ {a d : ℝ}, (0 : ℝ) ∈ Ioo a d →
      (∀ t ∈ Ioo a d, quadraticMorseGradientFlow t z ∈ c₁.target ∧
        c₁.symm (quadraticMorseGradientFlow t z) ∈ U₁) →
      ∀ t ∈ Ioo a d, Φ (c₁.symm z, t) = c₁.symm (quadraticMorseGradientFlow t z))
    (hModel₂ : ∀ z : E₂ × V₂, ∀ {a d : ℝ}, (0 : ℝ) ∈ Ioo a d →
      (∀ t ∈ Ioo a d, quadraticMorseGradientFlow t z ∈ c₂.target ∧
        c₂.symm (quadraticMorseGradientFlow t z) ∈ U₂) →
      ∀ t ∈ Ioo a d, Φ (c₂.symm z, t) = c₂.symm (quadraticMorseGradientFlow t z)) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧
      ∃ e : C(sphere (0 : V₁) r, {y : M // f y = b}),
      ∃ j : C(sphere (0 : E₂) s, {y : M // f y = b}),
        IsClosedEmbedding e ∧ IsClosedEmbedding j ∧
        (∀ x, ∃ t, (e x).val = Φ (c₁.symm (0, x.val), t)) ∧
        (∀ y, ∃ t, (j y).val = Φ (c₂.symm (y.val, 0), t)) ∧
        (∀ z : {y : M // f y = b},
          z ∈ range e ↔ Tendsto (fun t => Φ (z.val, t)) atBot (𝓝 p)) ∧
        (∀ z : {y : M // f y = b},
          z ∈ range j ↔ Tendsto (fun t => Φ (z.val, t)) atTop (𝓝 q)) ∧
        ∃ (S : OpenPartialHomeomorph (E₁ × V₁) M) (T : OpenPartialHomeomorph (E₂ × V₂) M),
          ContMDiffOn (Model (E₁ × V₁)) (Model F) ∞ S S.source ∧
          ContMDiffOn (Model F) (Model (E₁ × V₁)) ∞ S.symm S.target ∧
          ContMDiffOn (Model (E₂ × V₂)) (Model F) ∞ T T.source ∧
          ContMDiffOn (Model F) (Model (E₂ × V₂)) ∞ T.symm T.target ∧
          (∀ x, ((0 : E₁), x.val) ∈ S.source ∧ (e x).val = S (0, x.val)) ∧
          ∀ y, (y.val, (0 : V₂)) ∈ T.source ∧ (j y).val = T (y.val, 0) := by
  obtain ⟨R₁, hR₁, hBall₁, hSpheres₁⟩ :=
    exists_morseFlow_local_level_spheres f c₁ hp h₀₁ hQ₁ Φ hU₁ hpU hUS₁ hModel₁
  obtain ⟨R₂, hR₂, hBall₂, hSpheres₂⟩ :=
    exists_morseFlow_local_level_spheres f c₂ hq h₀₂ hQ₂ Φ hU₂ hqU hUS₂ hModel₂
  let r := min R₁ (Real.sqrt (b - f p)) / 2
  let s := min R₂ (Real.sqrt (f q - b)) / 2
  have hr : 0 < r := half_pos (lt_min hR₁ (Real.sqrt_pos.2 (sub_pos.mpr hpb)))
  have hs : 0 < s := half_pos (lt_min hR₂ (Real.sqrt_pos.2 (sub_pos.mpr hbq)))
  have hRr : r < min R₁ (Real.sqrt (b - f p)) := by dsimp [r] at hr ⊢; linarith
  have hRs : s < min R₂ (Real.sqrt (f q - b)) := by dsimp [s] at hs ⊢; linarith
  have hrSq := (Real.lt_sqrt hr.le).mp (hRr.trans_le (min_le_right _ _))
  have hsSq := (Real.lt_sqrt hs.le).mp (hRs.trans_le (min_le_right _ _))
  obtain ⟨_, e₀, _, hE₀, _, he₀⟩ := hSpheres₁ r hr (hRr.trans_le (min_le_left _ _))
  obtain ⟨j₀, _, hJ₀, _, hj₀, _⟩ := hSpheres₂ s hs (hRs.trans_le (min_le_left _ _))
  let a := f p + r ^ 2
  let d := f q - s ^ 2
  let l := (f p + a) / 2
  let u := (d + f q) / 2
  have hpa : f p < a := lt_add_of_pos_right _ (sq_pos_of_pos hr)
  have hdq : d < f q := sub_lt_self _ (sq_pos_of_pos hs)
  have hab : a < b := by dsimp [a]; linarith
  have hbd : b < d := by dsimp [d]; linarith
  have hl : l < a := by dsimp [l]; linarith
  have hu : d < u := by dsimp [u]; linarith
  have hLp : f p < l := by dsimp [l]; linarith
  have hUq : u < f q := by dsimp [u]; linarith
  have hPos (x : M) (hx : f x ∈ Icc l u) : (0 : ℝ) < mfderiv (Model F) R f x (W x) :=
    hBetween x ⟨hLp.trans_le hx.1, hx.2.trans_lt hUq⟩
  have ha : a ∈ Ioo l u := ⟨hl, hab.trans (hbd.trans hu)⟩
  have hb : b ∈ Ioo l u := ⟨hl.trans hab, hbd.trans hu⟩
  have hd : d ∈ Ioo l u := ⟨hl.trans (hab.trans hbd), hu⟩
  let : CompactSpace (sphere (0 : V₁) r) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace (sphere (0 : E₂) s) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨e, hE, he, _, heLimit, S₀, hS₀, hS₀i, hES⟩ :=
    exists_closedEmbedding_transport_on_compact_regular_band f hf W hW Φ hΦ hZero hFlow hAdd
      hNonneg (hCompact l u) hPos ha hb hab.ne e₀ hE₀ (fun x => (he₀ x).2.1)
  obtain ⟨j, hJ, hj, hjLimit, _, T₀, hT₀, hT₀i, hJT⟩ :=
    exists_closedEmbedding_transport_on_compact_regular_band f hf W hW Φ hΦ hZero hFlow hAdd
      hNonneg (hCompact l u) hPos hd hb hbd.ne' j₀ hJ₀ (fun y => (hj₀ y).2.1)
  have he' (x : sphere (0 : V₁) r) : ∃ t, (e x).val = Φ (c₁.symm (0, x.val), t) :=
    (he₀ x).1 ▸ he x
  have hj' (y : sphere (0 : E₂) s) : ∃ t, (j y).val = Φ (c₂.symm (y.val, 0), t) :=
    (hj₀ y).1 ▸ hj y
  have hRegular (w : M) (hw : f w = b) : (0 : ℝ) < mfderiv (Model F) R f w (W w) :=
    hBetween w (hw.symm ▸ ⟨hpb, hbq⟩)
  have hOrbitLevel (z : {y : M // f y = b}) (t : ℝ) (ht : f (Φ (z.val, t)) = b) :
      Φ (z.val, t) = z.val := by
    have hInit : f (Φ (z.val, 0)) = b := (congrArg f (hZero z.val)).trans z.property
    have heq := eq_orbit_times_of_same_regular_height f hf W Φ hFlow hNonneg hRegular z.val ht hInit
    rw [heq, hZero]
  refine ⟨r, s, hr, hs, e, j, hE, hJ, he', hj', ?_, ?_, ?_⟩
  · intro z
    constructor
    · rintro ⟨x, rfl⟩
      exact heLimit x p (he₀ x).2.2
    · intro hz
      have hne : z.val ≠ p := fun hh => hpb.ne ((congrArg f hh).symm.trans z.property)
      obtain ⟨t, v, hv⟩ := exists_morseGradientFlow_meets_positive_sphere
        c₁ Φ hZero hAdd hU₁ hUS₁ hModel₁ hpU h₀₁ hz hne hr
        (hRr.trans_le (min_le_left _ _)) hBall₁
      obtain ⟨w, hw⟩ := he' v
      have heq : (e v).val = Φ (z.val, t + w) := by rw [hw, hAdd, hv]
      exact ⟨v, Subtype.ext (heq.trans (hOrbitLevel z _ (heq ▸ (e v).property)))⟩
  · intro z
    constructor
    · rintro ⟨y, rfl⟩
      exact hjLimit y q (hj₀ y).2.2
    · intro hz
      have hne : z.val ≠ q := fun hh => hbq.ne (z.property.symm.trans (congrArg f hh))
      obtain ⟨t, v, hv⟩ := exists_morseGradientFlow_meets_negative_sphere
        c₂ Φ hZero hAdd hU₂ hUS₂ hModel₂ hqU h₀₂ hz hne hs
        (hRs.trans_le (min_le_left _ _)) hBall₂
      obtain ⟨w, hw⟩ := hj' v
      have heq : (j v).val = Φ (z.val, t + w) := by rw [hw, hAdd, hv]
      exact ⟨v, Subtype.ext (heq.trans (hOrbitLevel z _ (heq ▸ (j v).property)))⟩
  · let S := c₁.symm.trans S₀
    let T := c₂.symm.trans T₀
    have hS : ContMDiffOn (Model (E₁ × V₁)) (Model F) ∞ S S.source :=
      hS₀.comp (hci₁.mono inter_subset_left) inter_subset_right
    have hSi : ContMDiffOn (Model F) (Model (E₁ × V₁)) ∞ S.symm S.target := by
      rw [show S.symm = S₀.symm.trans c₁ from rfl]
      exact hc₁.comp (hS₀i.mono inter_subset_left) inter_subset_right
    have hT : ContMDiffOn (Model (E₂ × V₂)) (Model F) ∞ T T.source :=
      hT₀.comp (hci₂.mono inter_subset_left) inter_subset_right
    have hTi : ContMDiffOn (Model F) (Model (E₂ × V₂)) ∞ T.symm T.target := by
      rw [show T.symm = T₀.symm.trans c₂ from rfl]
      exact hc₂.comp (hT₀i.mono inter_subset_left) inter_subset_right
    refine ⟨S, T, hS, hSi, hT, hTi, ?_, ?_⟩
    · intro x
      have hz := hBall₁ (0, x.val) (by
        rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg x.val),
          mem_sphere_zero_iff_norm.mp x.property]
        exact hRr.trans_le (min_le_left _ _))
      have heq := (he₀ x).1
      have hIn : c₁.symm (0, x.val) ∈ S₀.source := heq ▸ (hES x).1
      exact ⟨⟨hz.1, hIn⟩, (hES x).2.trans (congrArg S₀ heq)⟩
    · intro y
      have hz := hBall₂ (y.val, 0) (by
        rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg y.val),
          mem_sphere_zero_iff_norm.mp y.property]
        exact hRs.trans_le (min_le_left _ _))
      have heq := (hj₀ y).1
      have hIn : c₂.symm (y.val, 0) ∈ T₀.source := heq ▸ (hJT y).1
      exact ⟨⟨hz.1, hIn⟩, (hJT y).2.trans (congrArg T₀ heq)⟩

end

end Uniruledness.AbelianCover
