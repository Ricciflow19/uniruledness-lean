import Uniruledness.AbelianCover.SmoothSphereNormalization
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Order.ProjIcc

/-! A sphere has no positive-degree homotopy below its dimension.
Approximation of a cube map relative to its boundary lets one find
a direction outside the cone on the approximating map. -/

namespace Uniruledness.AbelianCover

open Function Metric Set
open scoped ContDiff Topology unitInterval

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev S := sphere (0 : E) 1

omit [FiniteDimensional ℝ E] in
private theorem genLoop_nullhomotopic_of_missing_sphere_point {N : Type*} [Nonempty N]
    {p₀ pole : S (E := E)} (p : GenLoop N (S (E := E)) p₀) (hMiss : ∀ x, p x ≠ pole) :
    GenLoop.Homotopic p GenLoop.const := by
  let c := stereographic (norm_eq_of_mem_sphere pole)
  have hSource (x : N → I) : p x ∈ c.source := by
    rw [show c.source = {pole}ᶜ from stereographic_source _]
    exact hMiss x
  obtain ⟨i⟩ := (inferInstance : Nonempty N)
  have hBase : p₀ ∈ c.source := by
    have h := hSource (fun _ => 0)
    rwa [GenLoop.boundary p _ ⟨i, Or.inl rfl⟩] at h
  have hp : Continuous (fun x => c (p x)) :=
    c.continuousOn.comp_continuous (p : C(N → I, S (E := E))).continuous hSource
  let v (z : I × (N → I)) := c (p z.2) + z.1.val • (c p₀ - c (p z.2))
  have hV : Continuous v := by
    exact (hp.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_const.sub (hp.comp continuous_snd)))
  refine ⟨{ toFun := c.symm ∘ v
            continuous_toFun := c.symm.continuousOn.comp_continuous hV (fun z => by
              rw [OpenPartialHomeomorph.symm_source, show c.target = univ from stereographic_target _]
              exact mem_univ _)
            map_zero_left := fun x => ?_
            map_one_left := fun x => ?_
            prop' := fun t x hx => ?_ }⟩
  · change c.symm (c (p x) + (0 : ℝ) • (c p₀ - c (p x))) = p x
    rw [zero_smul, add_zero, c.left_inv (hSource x)]
  · change c.symm (c (p x) + (1 : ℝ) • (c p₀ - c (p x))) = p₀
    rw [one_smul, add_sub_cancel, c.left_inv hBase]
  · change c.symm (c (p x) + t.val • (c p₀ - c (p x))) = p x
    rw [GenLoop.boundary p x hx, sub_self, smul_zero, add_zero, c.left_inv hBase]

/-- A generalized unit-sphere loop whose cube dimension is less than
the dimension of the sphere is nullhomotopic relative to its boundary. -/
theorem sphere_genLoop_nullhomotopic_of_card_add_one_lt_finrank
    {N : Type*} [Fintype N] [Nonempty N] (p₀ : S (E := E)) (p : GenLoop N (S (E := E)) p₀)
    (hDim : Fintype.card N + 1 < Module.finrank ℝ E) :
    GenLoop.Homotopic p GenLoop.const := by
  let embed (c : N → I) : N → ℝ := fun i => (c i).val
  let clamp (x : N → ℝ) : N → I := fun i => projIcc 0 1 zero_le_one (x i)
  have hEmbed : Continuous embed := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hClamp : Continuous clamp := continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)
  have hLeft (c : N → I) : clamp (embed c) = c := by
    funext i
    exact projIcc_val zero_le_one (c i)
  let f (x : N → ℝ) : E := (p (clamp x)).val - p₀.val
  have hf : Continuous f :=
    (continuous_subtype_val.comp ((p : C(N → I, S (E := E))).continuous.comp hClamp)).sub continuous_const
  obtain ⟨g, hg, hClose, hSupp⟩ :=
    hf.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => 1 / 2) continuous_const (fun _ => by norm_num)
  let A (x : N → ℝ) := g x + p₀.val
  let err (x : N → I) := A (embed x) - (p x).val
  have hErr (x : N → I) : ‖err x‖ < 1 / 2 := by
    have h := hClose (embed x)
    rw [dist_eq_norm] at h
    change ‖g (embed x) - ((p (clamp (embed x))).val - p₀.val)‖ < 1 / 2 at h
    rw [hLeft] at h
    simpa only [err, A, sub_sub_eq_add_sub, add_comm p₀.val] using h
  have hFixed (x : N → I) (hx : x ∈ Cube.boundary N) : A (embed x) = p₀.val := by
    have hF : f (embed x) = 0 := by
      change (p (clamp (embed x))).val - p₀.val = 0
      rw [hLeft, GenLoop.boundary p x hx, sub_self]
    have hG : g (embed x) = 0 := by
      by_contra hNZ
      exact (hSupp hNZ) hF
    simp [A, hG]
  let V (z : I × (N → I)) : E := (p z.2).val + z.1.val • err z.2
  have hV : Continuous V := by
    dsimp [V, err, A, embed]
    fun_prop
  have hNonzero (z : I × (N → I)) : V z ≠ 0 := by
    intro hz
    have hBound : ‖z.1.val • err z.2‖ ≤ ‖err z.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg z.1.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) z.1.2.2
    have hEq : (p z.2).val = -(z.1.val • err z.2) := eq_neg_of_add_eq_zero_left hz
    have hNorm := norm_eq_of_mem_sphere (p z.2)
    rw [hEq, norm_neg] at hNorm
    linarith [hErr z.2]
  have hV_one (x : N → I) : V (1, x) = A (embed x) := by
    change (p x).val + (1 : ℝ) • (A (embed x) - (p x).val) = _
    rw [one_smul, add_sub_cancel]
  let H : C(I × (N → I), S (E := E)) := ⟨fun z => sphereNormalize p₀ (V z),
    sphereNormalize_continuous_comp p₀ hV hNonzero⟩
  let q : GenLoop N (S (E := E)) p₀ := ⟨H.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩, by
    intro x hx
    change sphereNormalize p₀ (V (1, x)) = p₀
    rw [hV_one, hFixed x hx, sphereNormalize_of_mem]⟩
  have hHom : GenLoop.Homotopic p q := by
    refine ⟨{ toFun := H
              continuous_toFun := H.continuous
              map_zero_left := fun x => ?_
              map_one_left := fun _ => rfl
              prop' := fun t x hx => ?_ }⟩
    · change sphereNormalize p₀ ((p x).val + (0 : ℝ) • err x) = p x
      rw [zero_smul, add_zero, sphereNormalize_of_mem]
    · change sphereNormalize p₀ (V (t, x)) = p x
      have he : err x = 0 := by rw [show err x = A (embed x) - (p x).val from rfl, hFixed x hx,
        GenLoop.boundary p x hx, sub_self]
      unfold V
      rw [he, smul_zero, add_zero, sphereNormalize_of_mem]
  let cone (z : (N → ℝ) × ℝ) := z.2 • A z.1
  have hCone : Differentiable ℝ cone := differentiable_snd.smul ((hg.differentiable (by simp)).comp
    differentiable_fst |>.add (differentiable_const p₀.val))
  have hDims : Module.finrank ℝ ((N → ℝ) × ℝ) < Module.finrank ℝ E := by
    simpa [Module.finrank_prod, Module.finrank_pi_fintype] using hDim
  obtain ⟨y, hy⟩ := (hCone.dense_compl_range_of_finrank_lt_finrank hDims).nonempty
  have hy₀ : y ≠ 0 := by
    rintro rfl
    exact hy ⟨(0, 0), zero_smul ℝ _⟩
  let pole := sphereNormalize p₀ y
  apply hHom.trans (genLoop_nullhomotopic_of_missing_sphere_point q (pole := pole) ?_)
  intro x hx
  have hA₀ : A (embed x) ≠ 0 := hV_one x ▸ hNonzero (1, x)
  have he : ‖A (embed x)‖⁻¹ • A (embed x) = ‖y‖⁻¹ • y := by
    have h := congrArg Subtype.val hx
    change (sphereNormalize p₀ (V (1, x))).val = (sphereNormalize p₀ y).val at h
    simpa [hV_one, sphereNormalize, hA₀, hy₀] using h
  have h := congrArg (fun w : E => ‖y‖ • w) he
  rw [smul_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy₀), one_smul] at h
  exact hy ⟨(embed x, ‖y‖ * ‖A (embed x)‖⁻¹), h⟩

/-- All positive-degree homotopy groups of a sphere below its
dimension are trivial. -/
theorem subsingleton_homotopyGroup_unitSphere_of_card_add_one_lt_finrank
    {N : Type*} [Fintype N] [Nonempty N] (p₀ : S (E := E))
    (hDim : Fintype.card N + 1 < Module.finrank ℝ E) :
    Subsingleton (HomotopyGroup N (S (E := E)) p₀) := by
  refine ⟨fun a b => ?_⟩
  induction a, b using Quotient.inductionOn₂ with
  | _ p q =>
    exact Quotient.sound ((sphere_genLoop_nullhomotopic_of_card_add_one_lt_finrank p₀ p hDim).trans
      (sphere_genLoop_nullhomotopic_of_card_add_one_lt_finrank p₀ q hDim).symm)

end

end Uniruledness.AbelianCover
