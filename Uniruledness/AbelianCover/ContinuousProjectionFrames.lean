import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Transport of finite frames along continuous homotopies of linear
projections. A common time subdivision works on a compact parameter space. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Submodule Topology unitInterval

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : Type*}

/-- Projection onto a sufficiently close range preserves independence
of a frame in the original range. -/
theorem linearIndependent_map_of_close_projections {P Q : E →L[ℝ] E} {v : J → E}
    (h : ‖Q - P‖ < 1) (hv : ∀ j, P (v j) = v j) (hLI : LinearIndependent ℝ v) :
    LinearIndependent ℝ (fun j => Q (v j)) := by
  have hFixed {w : E} (hw : w ∈ Submodule.span ℝ (range v)) : P w = w := by
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hv j
    | zero => exact map_zero P
    | add x y hx hy hX hY => rw [map_add, hX, hY]
    | smul a x hx hX => rw [map_smul, hX]
  apply hLI.map_injOn Q.toLinearMap
  intro x hx y hy he
  have hW := hFixed ((Submodule.span ℝ (range v)).sub_mem hx hy)
  have hQ : Q (x - y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr he
  have hNorm : ‖(Q - P) (x - y)‖ = ‖x - y‖ := by
    change ‖Q (x - y) - P (x - y)‖ = ‖x - y‖
    rw [hQ, hW, zero_sub, norm_neg]
  have hBound := (Q - P).le_opNorm (x - y)
  rw [hNorm] at hBound
  by_contra hn
  have hn' : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  exact (not_lt_of_ge hBound) (by nlinarith)

private def scaledProjectionTime (n k : ℕ) (t : I) : I :=
  projIcc 0 1 zero_le_one ((k : ℝ) / ((n : ℝ) + 1) * t.val)

private theorem scaledProjectionTime_continuous (n k : ℕ) : Continuous (scaledProjectionTime n k) :=
  continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)

private theorem scaledProjectionTime_val (n k : ℕ) (hk : k ≤ n + 1) (t : I) :
    (scaledProjectionTime n k t).val = (k : ℝ) / ((n : ℝ) + 1) * t.val := by
  rw [scaledProjectionTime, projIcc_of_mem]
  · have hK : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk
    have hN : 0 < (n : ℝ) + 1 := by positivity
    refine ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg k) hN.le) t.property.1, ?_⟩
    rw [div_mul_eq_mul_div, div_le_one hN]
    calc
      (k : ℝ) * t.val ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left t.property.2 (by positivity)
      _ ≤ (n : ℝ) + 1 := by simpa using hK

private theorem scaledProjectionTime_first (n : ℕ) (t : I) : scaledProjectionTime n 0 t = 0 := by
  apply Subtype.ext
  rw [scaledProjectionTime_val n 0 (by omega)]
  simp

private theorem scaledProjectionTime_last (n : ℕ) (t : I) : scaledProjectionTime n (n + 1) t = t := by
  apply Subtype.ext
  rw [scaledProjectionTime_val n (n + 1) le_rfl t, Nat.cast_add, Nat.cast_one,
    div_self (by positivity : (n : ℝ) + 1 ≠ 0), one_mul]

private theorem scaledProjectionTime_at_zero (n k : ℕ) : scaledProjectionTime n k 0 = 0 := by
  apply Subtype.ext
  simp [scaledProjectionTime]

private theorem scaledProjectionTime_step_dist (n k : ℕ) (hk : k + 1 ≤ n + 1) (t : I) :
    dist (scaledProjectionTime n (k + 1) t) (scaledProjectionTime n k t) ≤ 1 / ((n : ℝ) + 1) := by
  change dist (scaledProjectionTime n (k + 1) t).val (scaledProjectionTime n k t).val ≤ _
  rw [Real.dist_eq, scaledProjectionTime_val n (k + 1) hk t,
    scaledProjectionTime_val n k (by omega) t]
  have he : ((k + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) * t.val - (k : ℝ) / ((n : ℝ) + 1) * t.val =
      t.val / ((n : ℝ) + 1) := by push_cast; ring
  rw [he, abs_of_nonneg (div_nonneg t.property.1 (by positivity))]
  exact div_le_div_of_nonneg_right t.property.2 (by positivity)

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- A continuous independent frame at time zero lifts along any
homotopy of projections over a compact parameter space. At a
parameter where the projection stays constant, the frame stays fixed. -/
theorem continuous_frame_transport_of_projection_homotopy
    (P : C(I × X, E →L[ℝ] E)) (hP : ∀ z w, P z (P z w) = P z w)
    (f : C(X, J → E)) (hf : ∀ x, LinearIndependent ℝ (f x))
    (hFix : ∀ x j, P (0, x) (f x j) = f x j) :
    ∃ F : C(I × X, J → E),
      (∀ z, LinearIndependent ℝ (F z)) ∧
      (∀ z j, P z (F z j) = F z j) ∧
      (∀ x, F (0, x) = f x) ∧
      (∀ x, (∀ t, P (t, x) = P (0, x)) → ∀ t, F (t, x) = f x) := by
  have hu := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous P.continuous)
  obtain ⟨δ, hδ, hNear⟩ := hu 1 zero_lt_one
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let time (k : ℕ) (z : I × X) := (scaledProjectionTime n k z.1, z.2)
  have hTime (k : ℕ) : Continuous (time k) :=
    ((scaledProjectionTime_continuous n k).comp continuous_fst).prodMk continuous_snd
  have hstep (k : ℕ) (hk : k + 1 ≤ n + 1) (z : I × X) :
      ‖P (time (k + 1) z) - P (time k z)‖ < 1 := by
    rw [← dist_eq_norm]
    apply hNear
    change max (dist (scaledProjectionTime n (k + 1) z.1) (scaledProjectionTime n k z.1))
      (dist z.2 z.2) < δ
    rw [dist_self, max_eq_left dist_nonneg]
    exact (scaledProjectionTime_step_dist n k hk z.1).trans_lt hn
  let frames : ℕ → I × X → J → E := Nat.rec (fun z => f z.2)
    (fun k prev z j => P (time (k + 1) z) (prev z j))
  have hCont (k : ℕ) : Continuous (frames k) := by
    induction k with
    | zero => exact f.continuous.comp continuous_snd
    | succ k ih =>
      apply continuous_pi
      intro j
      exact (P.continuous.comp (hTime (k + 1))).clm_apply (continuous_pi_iff.mp ih j)
  have hFrames (k : ℕ) (hk : k ≤ n + 1) :
      ∀ z, LinearIndependent ℝ (frames k z) ∧ ∀ j, P (time k z) (frames k z j) = frames k z j := by
    induction k with
    | zero =>
      intro z
      refine ⟨hf z.2, ?_⟩
      intro j
      change P (time 0 z) (f z.2 j) = f z.2 j
      simpa only [time, scaledProjectionTime_first] using hFix z.2 j
    | succ k ih =>
      intro z
      obtain ⟨hI, hF⟩ := ih (by omega) z
      exact ⟨linearIndependent_map_of_close_projections (hstep k hk z) hF hI,
        fun j => hP (time (k + 1) z) (frames k z j)⟩
  have hConst (k : ℕ) (x : X) (t : I) (h : ∀ i, P (time i (t, x)) = P (0, x)) :
      frames k (t, x) = f x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      funext j
      change P (time (k + 1) (t, x)) (frames k (t, x) j) = _
      rw [h, ih, hFix]
  refine ⟨⟨frames (n + 1), hCont (n + 1)⟩, fun z => (hFrames (n + 1) le_rfl z).1,
    fun z j => ?_, fun x => ?_, fun x h t => hConst (n + 1) x t (fun i => h _)⟩
  · change P z (frames (n + 1) z j) = frames (n + 1) z j
    simpa only [time, scaledProjectionTime_last, Prod.eta] using (hFrames (n + 1) le_rfl z).2 j
  · exact hConst (n + 1) x 0 (fun i => by simp [time, scaledProjectionTime_at_zero])

end

end Uniruledness.AbelianCover
