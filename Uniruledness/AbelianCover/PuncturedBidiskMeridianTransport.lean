import Uniruledness.AbelianCover.LoopFamilyBasepointTransport
import Uniruledness.AbelianCover.PuncturedBidiskMeridians

/-!
# Carrying one active meridian across a bidisk crossing
-/

namespace Uniruledness.AbelianCover

open Set unitInterval Path.Homotopic Path.Homotopic.Quotient

noncomputable section

private def mixComplex (t : I) (x y : ℂ) : ℂ :=
  (1 - (t : ℝ)) • x + (t : ℝ) • y

private theorem mixComplex_mem_ball (t : I) {ρ : ℝ} {x y : ℂ}
    (hx : x ∈ Metric.ball 0 ρ) (hy : y ∈ Metric.ball 0 ρ) : mixComplex t x y ∈ Metric.ball 0 ρ :=
  convex_ball (0 : ℂ) ρ hx hy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))

private theorem mixComplex_ne_zero_of_positive_smul (t : I) {x y : ℂ} {c : ℝ}
    (hy : y ≠ 0) (hc : 0 < c) (hxy : x = c • y) : mixComplex t x y ≠ 0 := by
  rw [mixComplex, hxy, smul_smul, ← add_smul]
  apply smul_ne_zero _ hy
  apply ne_of_gt
  rcases eq_or_lt_of_le t.property.1 with ht | ht
  · simpa [← ht] using hc
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) hc.le) ht

private theorem mixComplex_im_neg (t : I) {x y : ℂ} (hx : x.im < 0) (hy : y.im < 0) :
    (mixComplex t x y).im < 0 := by
  change Complex.imCLM ((1 - (t : ℝ)) • x + (t : ℝ) • y) < 0
  rw [map_add, map_smul, map_smul]
  change (1 - (t : ℝ)) * x.im + (t : ℝ) * y.im < 0
  rcases eq_or_lt_of_le t.property.1 with ht | ht
  · simpa [← ht] using hx
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) hx.le)
      (mul_neg_of_pos_of_neg ht hy)

private def puncturedDiskLowerStraightPath {ρ : ℝ} {x y : puncturedComplexDisk ρ}
    (hx : x.val.im < 0) (hy : y.val.im < 0) : Path x y where
  toFun t := ⟨mixComplex t x.val y.val, mixComplex_mem_ball t x.property.1 y.property.1,
    fun h => by
      have hIm := mixComplex_im_neg t hx hy
      rw [mem_singleton_iff.mp h, Complex.zero_im] at hIm
      exact (lt_irrefl (0 : ℝ)) hIm⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold mixComplex
    fun_prop
  source' := by apply Subtype.ext; simp [mixComplex]
  target' := by apply Subtype.ext; simp [mixComplex]

/-- A straight path in the punctured bidisk when both coordinates of
both endpoints have negative imaginary part. -/
def puncturedBidiskLowerStraightPath {ρ : ℝ} {x y : puncturedComplexDisk ρ × puncturedComplexDisk ρ}
    (hx : x.1.val.im < 0 ∧ x.2.val.im < 0) (hy : y.1.val.im < 0 ∧ y.2.val.im < 0) : Path x y :=
  (puncturedDiskLowerStraightPath hx.1 hy.1).prod (puncturedDiskLowerStraightPath hx.2 hy.2)

theorem puncturedBidiskLowerStraightPath_coordinates {ρ : ℝ} {x y : puncturedComplexDisk ρ × puncturedComplexDisk ρ}
    (hx : x.1.val.im < 0 ∧ x.2.val.im < 0) (hy : y.1.val.im < 0 ∧ y.2.val.im < 0) (t : I) :
    ((puncturedBidiskLowerStraightPath hx hy t).1.val, (puncturedBidiskLowerStraightPath hx hy t).2.val) =
      (1 - (t : ℝ)) • (x.1.val, x.2.val) + (t : ℝ) • (y.1.val, y.2.val) :=
  rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two meridians of the first punctured disk agree under the straight-line
basepoint transport if their active circles differ by a positive scale
and each inactive loop stays in a half-disk. -/
theorem puncturedBidisk_meridian_transport {ρ c s₀ s₁ : ℝ}
    {x y : puncturedComplexDisk ρ × puncturedComplexDisk ρ} (p : Path x x) (q : Path y y)
    (hc : 0 < c) (hActive : ∀ t, (p t).1.val = c • (q t).1.val)
    (hp : ∀ t, 0 < s₀ * (p t).2.val.re) (hq : ∀ t, 0 < s₁ * (q t).2.val.re)
    (hx : x.2.val.im < 0) (hy : y.2.val.im < 0) :
    ∃ r : Path x y, (∀ t, (r t).1.val = (1 - (t : ℝ)) • x.1.val + (t : ℝ) • y.1.val ∧
        (r t).2.val = (1 - (t : ℝ)) • x.2.val + (t : ℝ) • y.2.val) ∧
      ((r.trans q).trans r.symm).Homotopic p := by
  let P := (p.map continuous_fst).prod (Path.refl x.2)
  let Q := (q.map continuous_fst).prod (Path.refl y.2)
  have hP : p.Homotopic P := Path.Homotopic.Quotient.eq.mp (puncturedBidisk_loop_eq_first_coordinate p hp)
  have hQ : q.Homotopic Q := Path.Homotopic.Quotient.eq.mp (puncturedBidisk_loop_eq_first_coordinate q hq)
  let C₁ (u : I × I) : puncturedComplexDisk ρ :=
    ⟨mixComplex u.1 (p u.2).1.val (q u.2).1.val, mixComplex_mem_ball u.1 (p u.2).1.property.1 (q u.2).1.property.1,
      fun h => (mixComplex_ne_zero_of_positive_smul u.1
        (fun h₀ => (q u.2).1.property.2 (mem_singleton_iff.mpr h₀)) hc (hActive u.2)) (mem_singleton_iff.mp h)⟩
  let C₂ (u : I × I) : puncturedComplexDisk ρ :=
    ⟨mixComplex u.1 x.2.val y.2.val, mixComplex_mem_ball u.1 x.2.property.1 y.2.property.1,
      fun h => by
        have hIm := mixComplex_im_neg u.1 hx hy
        rw [mem_singleton_iff.mp h, Complex.zero_im] at hIm
        exact (lt_irrefl (0 : ℝ)) hIm⟩
  have hC₁ : Continuous C₁ := by
    apply Continuous.subtype_mk
    unfold mixComplex
    fun_prop
  have hC₂ : Continuous C₂ := by
    apply Continuous.subtype_mk
    unfold mixComplex
    fun_prop
  let F : C(I × I, puncturedComplexDisk ρ × puncturedComplexDisk ρ) :=
    ⟨fun u => (C₁ u, C₂ u), hC₁.prodMk hC₂⟩
  have h₀ (t : I) : F (0, t) = P t := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [F, C₁, C₂, P, mixComplex]
  have h₁ (t : I) : F (1, t) = Q t := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [F, C₁, C₂, Q, mixComplex]
  let r : Path x y :=
    { toFun := fun t => F (t, 0)
      continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
      source' := (h₀ 0).trans P.source
      target' := (h₁ 0).trans Q.source }
  have hEnd (t : I) : F (t, 1) = r t := by
    apply Prod.ext
    · apply Subtype.ext
      change mixComplex t (p 1).1.val (q 1).1.val = mixComplex t (p 0).1.val (q 0).1.val
      rw [p.target, q.target, p.source, q.source]
    · rfl
  have h := loopFamily_basepoint_conjugation_homotopic F P Q r h₀ h₁ (fun _ => rfl) hEnd
  refine ⟨r, ?_, (((Path.Homotopic.refl r).hcomp hQ).hcomp (Path.Homotopic.refl r.symm)).trans
    (h.trans hP.symm)⟩
  intro t
  change mixComplex t (p 0).1.val (q 0).1.val = mixComplex t x.1.val y.1.val ∧ _ = _
  rw [p.source, q.source]
  exact ⟨rfl, rfl⟩

end

end Uniruledness.AbelianCover
