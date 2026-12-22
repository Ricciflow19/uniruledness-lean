import Uniruledness.AbelianCover.CollaredCircleHomotopyAnnulus
import Uniruledness.AbelianCover.RelativeEmbeddingIntoCompactManifold
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Uniruledness.AbelianCover.SphereNormalizationDifferential

/-! Relative general position on a collared annulus turns a circle
homotopy into an isotopy through smooth immersed embeddings. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

local instance smoothCircleIsotopyFromAnnulusDim : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

private abbrev J (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

variable {D F M Y : Type}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold (J F) ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold (J D) ∞ Y] [SecondCountableTopology Y]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Approximate the annulus by an embedded annulus relative to its
two marked circles. Its radial slices form a smooth circle isotopy
that avoids the obstacle away from the ends. -/
theorem exists_smooth_circle_isotopy_of_collared_annulus (p : Circle)
    (f : ℂ → M)
    (hf : ContinuousOn f {x | ‖x‖ ∈ Ioo (1 / 2 : ℝ) (9 / 2)})
    {O : Set ℂ} (hO : IsOpen O)
    (hCover : {x : ℂ | ‖x‖ = 1 ∨ ‖x‖ = 4} ⊆ O)
    (hSm : ContMDiffOn (J ℂ) (J F) ∞ f O)
    (hInj : InjOn f {x : ℂ | ‖x‖ = 1 ∨ ‖x‖ = 4})
    (hImm : ∀ x : ℂ, (‖x‖ = 1 ∨ ‖x‖ = 4) → Injective (mfderiv (J ℂ) (J F) f x))
    {k : Y → M} (hk : ContMDiff (J D) (J F) ∞ k)
    (hDim : 4 < finrank ℝ F) (hObsDim : 2 + finrank ℝ D < finrank ℝ F) :
    ∃ g : ℝ × Circle → M, ContMDiff ((J ℝ).prod (𝓡 1)) (J F) ∞ g ∧
      (∀ t : ℝ, Injective (fun z : Circle => g (t, z))) ∧
      (∀ t : ℝ, ∀ z : Circle, Injective (mfderiv (𝓡 1) (J F) (fun v => g (t, v)) z)) ∧
      (∀ z : Circle, g (0, z) = f z.val) ∧ (∀ z : Circle, g (1, z) = f ((4 : ℝ) • z.val)) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : Circle, g (t, z) ∉ range k := by
  let : Nonempty M := ⟨f p.val⟩
  let K := {x : ℂ | ‖x‖ ∈ Icc (3 / 4 : ℝ) (17 / 4)}
  let L := {x : ℂ | ‖x‖ = 1 ∨ ‖x‖ = 4}
  let U := {x : ℂ | ‖x‖ ∈ Ioo (1 / 2 : ℝ) (9 / 2)}
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_norm
  have hK : IsCompact K := by
    apply (isCompact_closedBall (0 : ℂ) (17 / 4)).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    intro x hx
    exact mem_closedBall.mpr (by simpa only [dist_zero_right] using hx.2)
  have hKU : K ⊆ U := fun _ hx =>
    ⟨(by norm_num : (1 : ℝ) / 2 < 3 / 4).trans_le hx.1,
      hx.2.trans_lt (by norm_num : (17 : ℝ) / 4 < 9 / 2)⟩
  have hL : IsClosed L := (isClosed_eq continuous_norm continuous_const).union
    (isClosed_eq continuous_norm continuous_const)
  have hLK : L ⊆ K := by
    intro z hz
    change ‖z‖ ∈ Icc (3 / 4 : ℝ) (17 / 4)
    rcases hz with h | h <;> rw [h] <;> norm_num [mem_Icc]
  obtain ⟨a, ha, hEmb, hAImm, hAvoid, ⟨H⟩⟩ :=
    exists_relative_immersed_embedding_in_local_coordinate_domain f hU hf hK hKU hL hLK
      hO hCover hSm hk (by simpa [Complex.finrank_real_complex] using hDim)
      (by rwa [Complex.finrank_real_complex]) hInj hImm
  have hFixed (x : ℂ) (hx : x ∈ L) : a x = f x :=
    (H.fst_eq_snd (show (⟨x, hLK hx⟩ : K) ∈ Subtype.val ⁻¹' L from hx)).symm
  let b (t : ℝ) := 1 + 3 * Real.smoothTransition t
  have hb0 (t : ℝ) : 1 ≤ b t := by
    dsimp [b]
    linarith [Real.smoothTransition.nonneg t]
  have hb1 (t : ℝ) : b t ≤ 4 := by
    dsimp [b]
    linarith [Real.smoothTransition.le_one t]
  have hbPos (t : ℝ) : 0 < b t := zero_lt_one.trans_le (hb0 t)
  have hbZero : b 0 = 1 := by simp [b, Real.smoothTransition.zero_of_nonpos]
  have hbOne : b 1 = 4 := by
    rw [show b 1 = 1 + 3 * Real.smoothTransition 1 from rfl,
      Real.smoothTransition.one_of_one_le le_rfl]
    norm_num
  let v (t : ℝ) (z : Circle) := b t • z.val
  have hv (t : ℝ) (z : Circle) : ‖v t z‖ = b t :=
    congrArg Prod.fst (polarCoordinates_smul (E := ℂ) p z (hbPos t))
  have hvK (t : ℝ) (z : Circle) : v t z ∈ K := by
    change ‖v t z‖ ∈ Icc (3 / 4 : ℝ) (17 / 4)
    rw [hv]
    exact ⟨(by norm_num : (3 : ℝ) / 4 ≤ 1).trans (hb0 t),
      (hb1 t).trans (by norm_num : (4 : ℝ) ≤ 17 / 4)⟩
  have hvInt (t : ℝ) (z : Circle) : K ∈ 𝓝 (v t z) := by
    have hO' : IsOpen {x : ℂ | ‖x‖ ∈ Ioo (3 / 4 : ℝ) (17 / 4)} := isOpen_Ioo.preimage continuous_norm
    have hm : v t z ∈ {x : ℂ | ‖x‖ ∈ Ioo (3 / 4 : ℝ) (17 / 4)} := by
      change ‖v t z‖ ∈ Ioo (3 / 4 : ℝ) (17 / 4)
      rw [hv]
      exact ⟨(by norm_num : (3 : ℝ) / 4 < 1).trans_le (hb0 t),
        (hb1 t).trans_lt (by norm_num : (4 : ℝ) < 17 / 4)⟩
    exact mem_of_superset (hO'.mem_nhds hm) (fun _ hz => Ioo_subset_Icc_self hz)
  have hvSm : ContMDiff ((J ℝ).prod (𝓡 1)) (J ℂ) ∞ (fun x : ℝ × Circle => v x.1 x.2) := by
    have hb : ContDiff ℝ ∞ b := contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
    exact (hb.contMDiff.comp contMDiff_fst).smul (contMDiff_coe_sphere.comp contMDiff_snd)
  let g (x : ℝ × Circle) := a (v x.1 x.2)
  refine ⟨g, ha.comp_contMDiff hvSm (fun x => hvK x.1 x.2), ?_, ?_, ?_, ?_, ?_⟩
  · intro t z w he
    have h := hEmb.injective (show (fun x : K => a x.val) ⟨v t z, hvK t z⟩ =
      (fun x : K => a x.val) ⟨v t w, hvK t w⟩ from he)
    have hV := congrArg Subtype.val h
    exact ((congrArg Prod.snd (polarCoordinates_smul (E := ℂ) p z (hbPos t))).symm.trans
      (congrArg (fun x => (polarCoordinates (E := ℂ) p x).2) hV)).trans
      (congrArg Prod.snd (polarCoordinates_smul (E := ℂ) p w (hbPos t)))
  · intro t z
    have hvt : ContMDiff (𝓡 1) (J ℂ) ∞ (v t) := by
      have hConst : ContMDiff (𝓡 1) (J ℝ) ∞ (fun _ : Circle => b t) := contMDiff_const
      have hVal : ContMDiff (𝓡 1) (J ℂ) ∞ (fun w : Circle => w.val) :=
        contMDiff_coe_sphere (E := ℂ) (n := 1)
      exact hConst.smul hVal
    have hD : Injective (mfderiv (𝓡 1) (J ℂ) (v t) z) := by
      let L : ℂ →L[ℝ] ℂ := b t • ContinuousLinearMap.id ℝ ℂ
      let j : Circle → ℂ := Subtype.val
      have hVal : ContMDiff (𝓡 1) (J ℂ) ∞ j := contMDiff_coe_sphere (E := ℂ) (n := 1)
      have hj : Injective (mfderiv (𝓡 1) (J ℂ) j z) := by
        have h := sphereTangentRetraction_comp_inclusion (m := 1) p z
        have hLeft : LeftInverse (sphereTangentRetraction (m := 1) p z)
            (mfderiv (𝓡 1) (J ℂ) j z) := fun w => DFunLike.congr_fun h w
        exact hLeft.injective
      have hLD : mfderiv (J ℂ) (J ℂ) L (j z) = L := by
        rw [mfderiv_eq_fderiv]
        exact L.hasFDerivAt.fderiv
      rw [show v t = L ∘ j from rfl, mfderiv_comp z
        (L.differentiable.differentiableAt.mdifferentiableAt)
        ((hVal z).mdifferentiableAt (by simp)), hLD]
      exact (smul_right_injective ℂ (hbPos t).ne').comp hj
    change Injective (mfderiv (𝓡 1) (J F) (a ∘ v t) z)
    rw [mfderiv_comp z ((ha.contMDiffAt (hvInt t z)).mdifferentiableAt (by simp))
      ((hvt z).mdifferentiableAt (by simp))]
    exact (hAImm _ (hvK t z)).comp hD
  · intro z
    change a (b 0 • z.val) = f z.val
    rw [hbZero, one_smul]
    exact hFixed _ (Or.inl (mem_sphere_zero_iff_norm.mp z.property))
  · intro z
    change a (b 1 • z.val) = f ((4 : ℝ) • z.val)
    refine (hFixed _ (Or.inr ((hv 1 z).trans hbOne))).trans ?_
    change f (b 1 • z.val) = f ((4 : ℝ) • z.val)
    rw [hbOne]
  · intro t ht z
    apply Set.disjoint_left.mp hAvoid
    have hMid₀ : 1 < b t := by dsimp [b]; linarith [Real.smoothTransition.pos_of_pos ht.1]
    have hMid₁ : b t < 4 := by dsimp [b]; linarith [Real.smoothTransition.lt_one_of_lt_one ht.2]
    have hNL : v t z ∉ L := by
      change ¬ (‖v t z‖ = 1 ∨ ‖v t z‖ = 4)
      rw [hv]
      exact not_or_intro hMid₀.ne' hMid₁.ne
    exact ⟨v t z, ⟨hvK t z, hNL⟩, rfl⟩

end

end Uniruledness.AbelianCover
