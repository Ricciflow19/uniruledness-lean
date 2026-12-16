import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Uniruledness.AbelianCover.TransportedLoopNormalClosure
import Uniruledness.AbelianCover.FundamentalGroupCircleRepresentative

/-! An attaching sphere of a local birth bounds in the lower sublevel:
expand in the negative directions, move past the birth, and contract
where the whole negative disk lies below the level. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped unitInterval

noncomputable section

variable {E V M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [TopologicalSpace M]

private abbrev Sphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

set_option maxHeartbeats 6200000 in
/-- In a separable birth chart, an attaching sphere is nullhomotopic
below the critical value when the outer negative cylinder fits below
that level and one end of the axis is below it. -/
theorem exists_nullhomotopic_attaching_sphere_in_separable_sublevel
    (f : M → ℝ) (T : OpenPartialHomeomorph (ℝ × (E × V)) M) (h : ℝ → ℝ)
    {l u s R r : ℝ} (hlu : l ≤ u) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hDomain : ∀ t ∈ Icc l u, ∀ v : E, ‖v‖ ≤ R → (t, (v, (0 : V))) ∈ T.source)
    (hHeight : ∀ t ∈ Icc l u, ∀ v : E, ‖v‖ ≤ R → f (T (t, (v, (0 : V)))) = h t - ‖v‖ ^ 2)
    (hStart : h u - r ^ 2 ≤ s) (hWall : ∀ t ∈ Icc l u, h t - R ^ 2 ≤ s) (hFinish : h l ≤ s) :
    ∃ g : C(Sphere E, f ⁻¹' Iic s), ∃ q : f ⁻¹' Iic s,
      (∀ z, (g z).val = T (u, (r • z.val, (0 : V)))) ∧
      g.Homotopic (ContinuousMap.const _ q) := by
  let A := {w : ℝ × ℝ | w.1 ∈ Icc l u ∧ w.2 ∈ Icc 0 R ∧ h w.1 - w.2 ^ 2 ≤ s}
  have hl : l ∈ Icc l u := ⟨le_rfl, hlu⟩
  have hu : u ∈ Icc l u := ⟨hlu, le_rfl⟩
  have hR : 0 ≤ R := hr.trans hrR
  let w₀ : A := ⟨(u, r), hu, ⟨hr, hrR⟩, hStart⟩
  let w₁ : A := ⟨(u, R), hu, ⟨hR, le_rfl⟩, hWall u hu⟩
  let w₂ : A := ⟨(l, R), hl, ⟨hR, le_rfl⟩, hWall l hl⟩
  let w₃ : A := ⟨(l, 0), hl, ⟨le_rfl, hR⟩, by simpa using hFinish⟩
  have hExpand (t : I) :
      (u, (1 - (t : ℝ)) * r + (t : ℝ) * R) ∈ A := by
    have hLower : r ≤ (1 - (t : ℝ)) * r + (t : ℝ) * R := by
      nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr hrR)]
    have hUpper : (1 - (t : ℝ)) * r + (t : ℝ) * R ≤ R := by
      nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hrR)]
    have hSq := pow_le_pow_left₀ hr hLower 2
    exact ⟨hu, ⟨hr.trans hLower, hUpper⟩, by linarith⟩
  let p₀ : Path w₀ w₁ :=
    { toFun := fun t => ⟨(u, (1 - (t : ℝ)) * r + (t : ℝ) * R), hExpand t⟩
      continuous_toFun := (continuous_const.prodMk
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const))).subtype_mk _
      source' := Subtype.ext (by simp [w₀])
      target' := Subtype.ext (by simp [w₁]) }
  have hCross (t : I) : ((1 - (t : ℝ)) * u + (t : ℝ) * l, R) ∈ A := by
    have ht : (1 - (t : ℝ)) * u + (t : ℝ) * l ∈ Icc l u := by
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hlu)]
      · nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr hlu)]
    exact ⟨ht, ⟨hR, le_rfl⟩, hWall _ ht⟩
  let p₁ : Path w₁ w₂ :=
    { toFun := fun t => ⟨((1 - (t : ℝ)) * u + (t : ℝ) * l, R), hCross t⟩
      continuous_toFun := ((((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)).prodMk continuous_const).subtype_mk _
      source' := Subtype.ext (by simp [w₁])
      target' := Subtype.ext (by simp [w₂]) }
  have hShrink (t : I) : (l, (1 - (t : ℝ)) * R) ∈ A := by
    have hB := mul_nonneg (sub_nonneg.mpr t.2.2) hR
    have hU := mul_le_of_le_one_left hR (by linarith [t.2.1] : 1 - (t : ℝ) ≤ 1)
    exact ⟨hl, ⟨hB, hU⟩, (sub_le_self _ (sq_nonneg _)).trans hFinish⟩
  let p₂ : Path w₂ w₃ :=
    { toFun := fun t => ⟨(l, (1 - (t : ℝ)) * R), hShrink t⟩
      continuous_toFun := (continuous_const.prodMk
        ((continuous_const.sub continuous_subtype_val).mul continuous_const)).subtype_mk _
      source' := Subtype.ext (by simp [w₂])
      target' := Subtype.ext (by simp [w₃]) }
  let p := (p₀.trans p₁).trans p₂
  let v (z : A × Sphere E) : E := z.1.val.2 • z.2.val
  have hNorm (z : A × Sphere E) : ‖v z‖ = z.1.val.2 := by
    change ‖z.1.val.2 • z.2.val‖ = z.1.val.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg z.1.2.2.1.1,
      mem_sphere_zero_iff_norm.mp z.2.property, mul_one]
  let Q (z : A × Sphere E) := (z.1.val.1, (v z, (0 : V)))
  have hQ : Continuous Q :=
    ((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk
      ((((continuous_snd.comp continuous_subtype_val).comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const)
  have hIn (z : A × Sphere E) : Q z ∈ T.source :=
    hDomain _ z.1.property.1 _ ((hNorm z).trans_le z.1.property.2.1.2)
  have hVal (z : A × Sphere E) : f (T (Q z)) ≤ s := by
    change f (T (z.1.val.1, (v z, 0))) ≤ s
    rw [hHeight _ z.1.property.1 _ ((hNorm z).trans_le z.1.property.2.1.2), hNorm]
    exact z.1.property.2.2
  let H : C(A × Sphere E, f ⁻¹' Iic s) :=
    ⟨fun z => ⟨T (Q z), hVal z⟩, (T.continuousOn.comp_continuous hQ hIn).subtype_mk _⟩
  let g : C(Sphere E, f ⁻¹' Iic s) :=
    H.comp ⟨fun z => (w₀, z), continuous_const.prodMk continuous_id⟩
  let q : f ⁻¹' Iic s := ⟨T (l, (0, 0)), by
    change f (T (l, ((0 : E), (0 : V)))) ≤ s
    rw [hHeight _ hl _ (by simpa using hR), norm_zero, zero_pow (by decide), sub_zero]
    exact hFinish⟩
  refine ⟨g, q, fun _ => rfl, ⟨?_⟩⟩
  refine { toFun := fun z => H (p z.1, z.2)
           continuous_toFun := H.continuous.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)
           map_zero_left := ?_
           map_one_left := ?_ }
  · intro z
    change H (p 0, z) = H (w₀, z)
    rw [p.source]
  · intro z
    change H (p 1, z) = q
    rw [p.target]
    apply Subtype.ext
    change T (l, ((0 : ℝ) • z.val, (0 : V))) = T (l, (0, 0))
    rw [zero_smul]

end

end Uniruledness.AbelianCover
