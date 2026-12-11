import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Uniruledness.AbelianCover.ToricBranchAffineArrangement

/-!
# Meridians of the real-parameter fibers of the affine arrangement
-/

namespace Uniruledness.AbelianCover

open Set unitInterval

noncomputable section

def toricBranchArrangementRealPuncture (i : Fin 4) (x : ℝ) : ℝ :=
  -((toricBranchArrangementSlope i : ℝ) * x + (toricBranchArrangementOffset i : ℝ))

private theorem realPuncture_continuous (i : Fin 4) : Continuous (toricBranchArrangementRealPuncture i) := by
  unfold toricBranchArrangementRealPuncture
  fun_prop

abbrev ToricBranchArrangementRealComplement :=
  {p : ℝ × ℂ // ∀ i, p.2 ≠ (toricBranchArrangementRealPuncture i p.1 : ℂ)}

/-- Real first coordinate and complex last coordinate in the affine arrangement. -/
def toricBranchArrangementRealComplementMap :
    C(ToricBranchArrangementRealComplement, toricComplexBranchComplement) where
  toFun p := ⟨toricComplexVertexMap 2 ![(p.val.1 : ℂ), 1, p.val.2], by
    apply (toricComplexBranchComplement_iff_avoids_divisors _).mpr
    intro i hi
    have h := (toricComplexBranchDivisor_chart 2 _ (toricComplexVertexMap_schemePoint 2) i _).mp hi
    rw [toricBranchArrangement_affine_branch_value] at h
    apply p.property i
    push_cast [toricBranchArrangementRealPuncture]
    linear_combination h⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (toricComplexVertexMap_openEmbedding 2).continuous.comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_ofReal.comp (continuous_fst.comp continuous_subtype_val)
    · exact continuous_const
    · exact continuous_snd.comp continuous_subtype_val

/-- A real parameter and a positive radius small enough to isolate one puncture. -/
abbrev ToricBranchMeridianParameters (i : Fin 4) :=
  {p : ℝ × ℝ // 0 < p.2 ∧ ∀ k, k ≠ i →
    p.2 < |toricBranchArrangementRealPuncture i p.1 - toricBranchArrangementRealPuncture k p.1|}

private def movingCircleCoordinate {i : Fin 4} (p : ToricBranchMeridianParameters i) (t : I) : ℂ :=
  (toricBranchArrangementRealPuncture i p.val.1 : ℂ) -
    (p.val.2 : ℂ) * Complex.I * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)

private theorem movingCircleCoordinate_dist {i : Fin 4} (p : ToricBranchMeridianParameters i) (t : I) :
    ‖movingCircleCoordinate p t - (toricBranchArrangementRealPuncture i p.val.1 : ℂ)‖ = p.val.2 := by
  rw [show movingCircleCoordinate p t - (toricBranchArrangementRealPuncture i p.val.1 : ℂ) =
    -((p.val.2 : ℂ) * Complex.I * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)) by
      unfold movingCircleCoordinate
      ring]
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_of_nonneg p.property.1.le,
    Complex.norm_I, Complex.norm_exp]
  simp [Complex.mul_re]

private theorem movingCirclePoint_mem {i : Fin 4} (p : ToricBranchMeridianParameters i) (t : I) (k : Fin 4) :
    movingCircleCoordinate p t ≠ (toricBranchArrangementRealPuncture k p.val.1 : ℂ) := by
  intro h
  have hNorm := movingCircleCoordinate_dist p t
  rw [h] at hNorm
  by_cases hk : k = i
  · subst k
    rw [sub_self, norm_zero] at hNorm
    exact p.property.1.ne' hNorm.symm
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at hNorm
    exact (p.property.2 k hk).ne hNorm.symm

/-- The isolated positive circles depend jointly continuously on radius,
real projection parameter, and circle parameter. -/
def toricBranchMovingMeridianCircle (i : Fin 4) :
    C(ToricBranchMeridianParameters i × I, ToricBranchArrangementRealComplement) where
  toFun p := ⟨(p.1.val.1, movingCircleCoordinate p.1 p.2), movingCirclePoint_mem p.1 p.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk ?_
    unfold movingCircleCoordinate
    have h := realPuncture_continuous i
    fun_prop

theorem toricBranchMovingMeridianCircle_endpoints (i : Fin 4) (p : ToricBranchMeridianParameters i) :
    toricBranchMovingMeridianCircle i (p, 0) = toricBranchMovingMeridianCircle i (p, 1) := by
  have hCoordinate : movingCircleCoordinate p 0 = movingCircleCoordinate p 1 := by
    simp [movingCircleCoordinate, Complex.ofReal_mul]
  apply Subtype.ext
  change (p.val.1, movingCircleCoordinate p 0) = (p.val.1, movingCircleCoordinate p 1)
  rw [hCoordinate]

private theorem lower_coordinate_avoids_punctures (x : ℝ) {w : ℂ} (hw : w.im < 0)
    (i : Fin 4) : w ≠ (toricBranchArrangementRealPuncture i x : ℂ) := by
  intro h
  rw [h, Complex.ofReal_im] at hw
  exact (lt_irrefl (0 : ℝ)) hw

/-- A common basepoint below the punctures in every real fiber. -/
def toricBranchMovingMeridianSection : C(ℝ, ToricBranchArrangementRealComplement) :=
  ⟨fun x => ⟨(x, -Complex.I), lower_coordinate_avoids_punctures x (by simp)⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

private def movingReferenceCoordinate {i : Fin 4} (p : ToricBranchMeridianParameters i) (t : I) : ℂ :=
  ((1 - (t : ℝ) : ℝ) : ℂ) * (-Complex.I) + ((t : ℝ) : ℂ) *
    ((toricBranchArrangementRealPuncture i p.val.1 : ℂ) - (p.val.2 : ℂ) * Complex.I)

private theorem movingReferenceCoordinate_im_neg {i : Fin 4} (p : ToricBranchMeridianParameters i) (t : I) :
    (movingReferenceCoordinate p t).im < 0 := by
  have h : (movingReferenceCoordinate p t).im =
      -(1 - (t : ℝ)) - (t : ℝ) * p.val.2 := by
    simp [movingReferenceCoordinate, Complex.add_im, Complex.mul_im, Complex.sub_im] <;> ring
  rw [h]
  rcases eq_or_lt_of_le t.property.1 with ht | ht
  · simp [← ht]
  · linarith [sub_nonneg.mpr t.property.2, mul_pos ht p.property.1]

/-- The straight reference paths to the circles stay below all punctures
and vary continuously with the meridian parameters. -/
def toricBranchMovingMeridianReference (i : Fin 4) :
    C(ToricBranchMeridianParameters i × I, ToricBranchArrangementRealComplement) where
  toFun p := ⟨(p.1.val.1, movingReferenceCoordinate p.1 p.2),
    lower_coordinate_avoids_punctures p.1.val.1 (movingReferenceCoordinate_im_neg p.1 p.2)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk ?_
    unfold movingReferenceCoordinate
    have h := realPuncture_continuous i
    fun_prop

theorem toricBranchMovingMeridianReference_stays_below (i : Fin 4)
    (p : ToricBranchMeridianParameters i) (t : I) :
    (toricBranchMovingMeridianReference i (p, t)).val.2.im < 0 :=
  movingReferenceCoordinate_im_neg p t

theorem toricBranchMovingMeridianReference_endpoints (i : Fin 4) (p : ToricBranchMeridianParameters i) :
    toricBranchMovingMeridianReference i (p, 0) = toricBranchMovingMeridianSection p.val.1 ∧
      toricBranchMovingMeridianReference i (p, 1) = toricBranchMovingMeridianCircle i (p, 0) := by
  have hZero : movingReferenceCoordinate p 0 = -Complex.I := by
    simp [movingReferenceCoordinate]
  have hOne : movingReferenceCoordinate p 1 = movingCircleCoordinate p 0 := by
    simp [movingReferenceCoordinate, movingCircleCoordinate]
  constructor
  · apply Subtype.ext
    change (p.val.1, movingReferenceCoordinate p 0) = (p.val.1, -Complex.I)
    rw [hZero]
  · apply Subtype.ext
    change (p.val.1, movingReferenceCoordinate p 1) = (p.val.1, movingCircleCoordinate p 0)
    rw [hOne]

/-- In the real slice, the branch equation is the difference from its
moving real puncture. -/
def toricBranchMovingMeridianBranchValue (i : Fin 4) : C(ToricBranchArrangementRealComplement, ℂ) :=
  ⟨fun z => z.val.2 - (toricBranchArrangementRealPuncture i z.val.1 : ℂ),
    (continuous_snd.comp continuous_subtype_val).sub
      (Complex.continuous_ofReal.comp ((realPuncture_continuous i).comp
        (continuous_fst.comp continuous_subtype_val)))⟩

theorem toricBranchMovingMeridianCircle_branchValue_eq (i k : Fin 4)
    (p : ToricBranchMeridianParameters i) (t : I) :
    toricBranchMovingMeridianBranchValue k (toricBranchMovingMeridianCircle i (p, t)) =
      ((toricBranchArrangementRealPuncture i p.val.1 -
        toricBranchArrangementRealPuncture k p.val.1 : ℝ) : ℂ) -
        (p.val.2 : ℂ) * Complex.I * Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) := by
  change movingCircleCoordinate p t - (toricBranchArrangementRealPuncture k p.val.1 : ℂ) = _
  unfold movingCircleCoordinate
  push_cast
  ring

theorem toricBranchMovingMeridianCircle_branchValue_radius (i : Fin 4)
    (p : ToricBranchMeridianParameters i) (t : I) :
    ‖toricBranchMovingMeridianBranchValue i (toricBranchMovingMeridianCircle i (p, t))‖ = p.val.2 :=
  movingCircleCoordinate_dist p t

end

end Uniruledness.AbelianCover
