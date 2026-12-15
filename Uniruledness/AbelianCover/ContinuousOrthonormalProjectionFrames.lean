import Uniruledness.AbelianCover.ContinuousProjectionFrames
import Uniruledness.AbelianCover.OrthogonalGramNormalization
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! Continuous Gram normalization upgrades projection frame transport
to orthonormal frame transport without moving frames that are already
orthonormal. -/

namespace Uniruledness.AbelianCover

open Function Matrix Metric Set Submodule Topology unitInterval
open scoped InnerProductSpace Norms.L2Operator

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Orthonormalize the columns by the positive inverse square root
of their Gram matrix. -/
def gramNormalizeFrame (v : J → E) : J → E := fun j =>
  ∑ i, (gramNormalization (Matrix.gram ℝ v)) i j • v i

/-- Gram normalization of an independent finite frame is orthonormal. -/
theorem gramNormalizeFrame_orthonormal {v : J → E} (hv : LinearIndependent ℝ v) :
    Orthonormal ℝ (gramNormalizeFrame v) := by
  let C := gramNormalization (Matrix.gram ℝ v)
  have h : Matrix.gram ℝ (gramNormalizeFrame v) = Cᴴ * (Matrix.gram ℝ v * C) := by
    ext i j
    change ⟪∑ k, C k i • v k, ∑ l, C l j • v l⟫_ℝ = _
    rw [← Matrix.star_dotProduct_gram_mulVec]
    simp only [dotProduct, Pi.star_apply, mulVec, Matrix.mul_apply, conjTranspose_apply]
  rw [← Matrix.gram_eq_one_iff_orthonormal, h, ← Matrix.mul_assoc]
  exact gramNormalization_orthonormal _ (Matrix.posDef_gram_of_linearIndependent hv)

/-- Orthonormalization preserves the span of an independent frame. -/
theorem gramNormalizeFrame_span {v : J → E} (hv : LinearIndependent ℝ v) :
    Submodule.span ℝ (range (gramNormalizeFrame v)) = Submodule.span ℝ (range v) := by
  let : FiniteDimensional ℝ (Submodule.span ℝ (range v)) :=
    FiniteDimensional.span_of_finite ℝ (finite_range v)
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self i)))
  · rw [finrank_span_eq_card (gramNormalizeFrame_orthonormal hv).linearIndependent,
      finrank_span_eq_card hv]

/-- The normalization keeps a frame that is already orthonormal. -/
theorem gramNormalizeFrame_of_orthonormal {v : J → E} (hv : Orthonormal ℝ v) :
    gramNormalizeFrame v = v := by
  have h := Matrix.gram_eq_one_iff_orthonormal.mpr hv
  funext j
  simp [gramNormalizeFrame, h, gramNormalization, Matrix.one_apply, ite_smul]

/-- If a linear operator fixes every original column, it also fixes
every normalized column. -/
theorem gramNormalizeFrame_fixed (P : E →L[ℝ] E) {v : J → E} (h : ∀ j, P (v j) = v j)
    (j : J) : P (gramNormalizeFrame v j) = gramNormalizeFrame v j := by
  simp only [gramNormalizeFrame, map_sum, map_smul, h]

variable {X : Type*} [TopologicalSpace X]

/-- Gram normalization is continuous on independent families of vectors. -/
theorem continuous_gramNormalizeFrame {F : X → J → E} (hF : Continuous F)
    (hLI : ∀ x, LinearIndependent ℝ (F x)) : Continuous (fun x => gramNormalizeFrame (F x)) := by
  let M : (J → J → ℝ) →ₗ[ℝ] Matrix J J ℝ :=
    { toFun := Matrix.of
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hGram : Continuous (fun x => Matrix.gram ℝ (F x)) :=
    M.continuous_of_finiteDimensional.comp (continuous_pi fun i => continuous_pi fun j =>
      (continuous_pi_iff.mp hF i).inner (continuous_pi_iff.mp hF j))
  have hN : Continuous (fun x => gramNormalization (Matrix.gram ℝ (F x))) :=
    gramNormalization_continuousOn.comp_continuous hGram
      (fun x => Matrix.posDef_gram_of_linearIndependent (hLI x))
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro i _
  let eval : Matrix J J ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact (eval.continuous_of_finiteDimensional.comp hN).smul (continuous_pi_iff.mp hF i)

variable {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y]

/-- A continuous orthonormal frame transports along a homotopy of
projections over a compact space, relative to any parameters where
the projection is constant. -/
theorem continuous_orthonormal_frame_transport_of_projection_homotopy
    (P : C(I × Y, E →L[ℝ] E)) (hP : ∀ z w, P z (P z w) = P z w)
    (f : C(Y, J → E)) (hf : ∀ x, Orthonormal ℝ (f x))
    (hFix : ∀ x j, P (0, x) (f x j) = f x j) :
    ∃ F : C(I × Y, J → E),
      (∀ z, Orthonormal ℝ (F z)) ∧
      (∀ z j, P z (F z j) = F z j) ∧
      (∀ x, F (0, x) = f x) ∧
      (∀ x, (∀ t, P (t, x) = P (0, x)) → ∀ t, F (t, x) = f x) := by
  obtain ⟨F, hI, hFixed, hInitial, hConst⟩ := continuous_frame_transport_of_projection_homotopy P hP f
    (fun x => (hf x).linearIndependent) hFix
  let G : C(I × Y, J → E) := ⟨fun z => gramNormalizeFrame (F z), continuous_gramNormalizeFrame F.continuous hI⟩
  refine ⟨G, fun z => gramNormalizeFrame_orthonormal (hI z),
    fun z j => gramNormalizeFrame_fixed (P z) (hFixed z) j, ?_, ?_⟩
  · intro x
    change gramNormalizeFrame (F (0, x)) = f x
    rw [hInitial, gramNormalizeFrame_of_orthonormal (hf x)]
  · intro x hx t
    change gramNormalizeFrame (F (t, x)) = f x
    rw [hConst x hx t, gramNormalizeFrame_of_orthonormal (hf x)]

end

end Uniruledness.AbelianCover
