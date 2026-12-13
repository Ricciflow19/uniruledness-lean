import Mathlib.Geometry.Manifold.PartitionOfUnity
import Uniruledness.AbelianCover.ComplexCoordinateRegularity

/-!
# Smooth primitives of holomorphic Čech cocycles
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Manifold

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℂ

set_option maxHeartbeats 5800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A holomorphic degree-one cocycle on any open cover of a complex
coordinate space has a smooth Čech primitive obtained by a locally
finite partition of unity. -/
theorem exists_smoothCechOnePrimitive {n : ℕ} {ι : Type*} (U : ι → Set (V n))
    (hOpen : ∀ i, IsOpen (U i)) (hCover : ∀ x : V n, ∃ i, x ∈ U i)
    (b : ι → ι → V n → ℂ) (hb : ∀ i j, DifferentiableOn ℂ (b i j) (U i ∩ U j))
    (hCocycle : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      b i k x = b i j x + b j k x) :
    ∃ w : ι → V n → ℂ, (∀ i, ContDiffOn ℝ ∞ (w i) (U i)) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → b i j x = w j x - w i x := by
  classical
  have hU : (univ : Set (V n)) ⊆ ⋃ i, U i := fun x _ => mem_iUnion.mpr (hCover x)
  obtain ⟨q, hq⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, V n))
    isClosed_univ U hOpen hU
  let w (i : ι) (x : V n) := ∑ᶠ k, q k x • b k i x
  refine ⟨w, ?_, ?_⟩
  · intro i x hx
    apply ContDiffAt.contDiffWithinAt (f := w i)
    apply q.contDiffAt_finsum
    intro k hk
    exact (contDiffOn_real_of_complexDifferentiableOn ((hOpen k).inter (hOpen i)) (hb k i)).contDiffAt
      (((hOpen k).inter (hOpen i)).mem_nhds ⟨hq k hk, hx⟩)
  · intro i j x hi hj
    let I := q.finsupport x
    have hOne : ∑ k ∈ I, q k x = 1 := q.sum_finsupport x (mem_univ x)
    have hSub (k : ι) (hk : k ∈ I) : b i j x = b k j x - b k i x := by
      have hn : q k x ≠ 0 := (q.mem_finsupport x).mp hk
      have hx : x ∈ U k := hq k (subset_closure hn)
      rw [hCocycle k i j x hx hi hj, add_sub_cancel_left]
    calc
      b i j x = (∑ k ∈ I, q k x) • b i j x := by rw [hOne, one_smul]
      _ = ∑ k ∈ I, q k x • (b k j x - b k i x) := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl (fun k hk => congrArg (q k x • ·) (hSub k hk))
      _ = w j x - w i x := by
        simp only [smul_sub, Finset.sum_sub_distrib, q.sum_finsupport_smul_eq_finsum, w, I]

end

end Uniruledness.AbelianCover
