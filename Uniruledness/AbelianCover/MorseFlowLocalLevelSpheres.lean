import Uniruledness.AbelianCover.MorseGradientStableDisks

/-! A local stable or unstable disk meets a nearby regular
height in its coordinate sphere. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E V M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [T2Space M]

/-- At every sufficiently small radius, the two coordinate
spheres embed at the heights `f p - r²` and `f p + r²`.
Their corresponding trajectories converge to the critical
point in forward and backward time respectively. -/
theorem exists_morseFlow_local_level_spheres
    (f : M → ℝ) (c : OpenPartialHomeomorph M (E × V))
    {p : M} (hp : p ∈ c.source) (h₀ : c p = 0)
    (hQ : ∀ x ∈ c.source, f x = f p + quadraticMorseFunction (c x))
    (Φ : M × ℝ → M) {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hUS : U ⊆ c.source)
    (hModel : ∀ z : E × V, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
      (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧
        c.symm (quadraticMorseGradientFlow t z) ∈ U) →
      ∀ t ∈ Ioo a b, Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z)) :
    ∃ R : ℝ, 0 < R ∧
      (∀ z ∈ ball (0 : E × V) R, z ∈ c.target ∧ c.symm z ∈ U) ∧
      ∀ r : ℝ, 0 < r → r < R →
      ∃ eNeg : C(sphere (0 : E) r, M), ∃ ePos : C(sphere (0 : V) r, M),
        IsClosedEmbedding eNeg ∧ IsClosedEmbedding ePos ∧
        (∀ x, eNeg x = c.symm (x.val, 0) ∧ f (eNeg x) = f p - r ^ 2 ∧
          Tendsto (fun t => Φ (eNeg x, t)) atTop (𝓝 p)) ∧
        ∀ x, ePos x = c.symm (0, x.val) ∧ f (ePos x) = f p + r ^ 2 ∧
          Tendsto (fun t => Φ (ePos x, t)) atBot (𝓝 p) := by
  obtain ⟨R₀, hR₀, hStable, hUnstable⟩ :=
    exists_morseGradientFlow_stable_unstable_disks c hp h₀ Φ hU hpU hUS hModel
  let O := c '' U
  have hO : IsOpen O := by
    rw [show O = c '' (c.source ∩ U) from congrArg (fun S => c '' S) (inter_eq_right.mpr hUS).symm]
    exact c.isOpen_image_source_inter hU
  have hO₀ : (0 : E × V) ∈ O := ⟨p, hpU, h₀⟩
  obtain ⟨R₁, hR₁, hBall⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hO₀)
  have hTarget {z : E × V} (hz : z ∈ ball (0 : E × V) R₁) :
      z ∈ c.target ∧ c.symm z ∈ U := by
    obtain ⟨y, hy, rfl⟩ := hBall hz
    exact ⟨c.map_source (hUS hy), (c.left_inv (hUS hy)).symm ▸ hy⟩
  refine ⟨min R₀ R₁, lt_min hR₀ hR₁, ?_, ?_⟩
  · intro z hz
    exact hTarget (ball_subset_ball (min_le_right _ _) hz)
  · intro r hr₀ hr
    have hr₁ : r < R₁ := hr.trans_le (min_le_right _ _)
    have hrS : r < R₀ := hr.trans_le (min_le_left _ _)
    let kNeg (x : sphere (0 : E) r) : E × V := (x.val, 0)
    let kPos (x : sphere (0 : V) r) : E × V := (0, x.val)
    have hNormNeg (x : sphere (0 : E) r) : ‖kNeg x‖ = r := by
      simp [kNeg, Prod.norm_def, mem_sphere_zero_iff_norm.mp x.property, hr₀.le]
    have hNormPos (x : sphere (0 : V) r) : ‖kPos x‖ = r := by
      simp [kPos, Prod.norm_def, mem_sphere_zero_iff_norm.mp x.property, hr₀.le]
    have hkNeg (x : sphere (0 : E) r) : kNeg x ∈ c.target :=
      (hTarget (mem_ball_zero_iff.mpr ((hNormNeg x).trans_lt hr₁))).1
    have hkPos (x : sphere (0 : V) r) : kPos x ∈ c.target :=
      (hTarget (mem_ball_zero_iff.mpr ((hNormPos x).trans_lt hr₁))).1
    let eNeg : C(sphere (0 : E) r, M) := ⟨c.symm ∘ kNeg, c.continuousOn_symm.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) hkNeg⟩
    let ePos : C(sphere (0 : V) r, M) := ⟨c.symm ∘ kPos, c.continuousOn_symm.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) hkPos⟩
    let : CompactSpace (sphere (0 : E) r) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    let : CompactSpace (sphere (0 : V) r) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hINeg : Injective eNeg := fun x y h =>
      Subtype.ext (congrArg (Prod.fst : E × V → E) (c.symm.injOn (hkNeg x) (hkNeg y) h))
    have hIPos : Injective ePos := fun x y h =>
      Subtype.ext (congrArg (Prod.snd : E × V → V) (c.symm.injOn (hkPos x) (hkPos y) h))
    refine ⟨eNeg, ePos, eNeg.continuous.isClosedEmbedding hINeg,
      ePos.continuous.isClosedEmbedding hIPos, ?_, ?_⟩
    · intro x
      have hx := mem_sphere_zero_iff_norm.mp x.property
      refine ⟨rfl, ?_, (hStable x.val (hx.trans_lt hrS)).2⟩
      change f (c.symm (kNeg x)) = f p - r ^ 2
      rw [hQ _ (c.map_target (hkNeg x)), c.right_inv (hkNeg x)]
      simp [quadraticMorseFunction, kNeg, hx, sub_eq_add_neg]
    · intro x
      have hx := mem_sphere_zero_iff_norm.mp x.property
      refine ⟨rfl, ?_, (hUnstable x.val (hx.trans_lt hrS)).2⟩
      change f (c.symm (kPos x)) = f p + r ^ 2
      rw [hQ _ (c.map_target (hkPos x)), c.right_inv (hkPos x)]
      simp [quadraticMorseFunction, kPos, hx]

end

end Uniruledness.AbelianCover
