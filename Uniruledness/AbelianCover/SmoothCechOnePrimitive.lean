import Mathlib.Geometry.Manifold.PartitionOfUnity
import Uniruledness.AbelianCover.ComplexCoordinateRegularity

/-!
# Smooth primitives of holomorphic Čech cocycles
-/

namespace Uniruledness.AbelianCover

open Filter Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℂ

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A locally finite smooth partition of unity gives a smooth
Čech primitive on any open subset of complex coordinate space. -/
theorem exists_smoothCechOnePrimitive_on_open {n : ℕ} {ι : Type*} {S : Set (V n)}
    (hS : IsOpen S) (U : ι → Set (V n)) (hOpen : ∀ i, IsOpen (U i))
    (hUS : ∀ i, U i ⊆ S) (hCover : ∀ x ∈ S, ∃ i, x ∈ U i)
    (b : ι → ι → V n → ℂ) (hb : ∀ i j, DifferentiableOn ℂ (b i j) (U i ∩ U j))
    (hCocycle : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      b i k x = b i j x + b j k x) :
    ∃ w : ι → V n → ℂ, (∀ i, ContDiffOn ℝ ∞ (w i) (U i)) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → b i j x = w j x - w i x := by
  classical
  let S₀ : Opens (V n) := ⟨S, hS⟩
  letI : LocallyCompactSpace S₀ := hS.locallyCompactSpace
  let U₀ (i : ι) : Set S₀ := Subtype.val ⁻¹' U i
  have hU₀ : (univ : Set S₀) ⊆ ⋃ i, U₀ i :=
    fun x _ => mem_iUnion.mpr (hCover x.val x.property)
  obtain ⟨q, hq⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, V n)) isClosed_univ U₀
    (fun i => (hOpen i).preimage continuous_subtype_val) hU₀
  let w₀ (i : ι) (x : S₀) := ∑ᶠ k, q k x • b k i x.val
  let w (i : ι) (x : V n) := if h : x ∈ S then w₀ i ⟨x, h⟩ else 0
  have hw (i : ι) (x : S₀) : w i x.val = w₀ i x := dite_eq_left x.property
  refine ⟨w, ?_, ?_⟩
  · intro i x hx
    let x₀ : S₀ := ⟨x, hUS i hx⟩
    have hh : ContMDiffAt (𝓘(ℝ, V n)) (𝓘(ℝ, ℂ)) ∞ (w₀ i) x₀ := by
      apply q.contMDiffAt_finsum
      intro k hk
      apply contMDiffAt_subtype_iff.mpr
      exact ((contDiffOn_real_of_complexDifferentiableOn ((hOpen k).inter (hOpen i)) (hb k i)).contDiffAt
        (((hOpen k).inter (hOpen i)).mem_nhds ⟨hq k hk, hx⟩)).contMDiffAt
    apply ContDiffAt.contDiffWithinAt
    apply ContMDiffAt.contDiffAt
    apply (contMDiffAt_subtype_iff (U := S₀) (x := x₀)).mp
    exact hh.congr_of_eventuallyEq (Eventually.of_forall (hw i))
  · intro i j x hi hj
    let x₀ : S₀ := ⟨x, hUS i hi⟩
    let I := q.finsupport x₀
    have hOne : ∑ k ∈ I, q k x₀ = 1 := q.sum_finsupport x₀ (mem_univ x₀)
    have hSub (k : ι) (hk : k ∈ I) : b i j x = b k j x - b k i x := by
      have hn : q k x₀ ≠ 0 := (q.mem_finsupport x₀).mp hk
      have hx : x ∈ U k := hq k (subset_closure hn)
      rw [hCocycle k i j x hx hi hj, add_sub_cancel_left]
    rw [hw j x₀, hw i x₀]
    calc
      b i j x = (∑ k ∈ I, q k x₀) • b i j x := by rw [hOne, one_smul]
      _ = ∑ k ∈ I, q k x₀ • (b k j x - b k i x) := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl (fun k hk => congrArg (q k x₀ • ·) (hSub k hk))
      _ = w₀ j x₀ - w₀ i x₀ := by
        simp only [smul_sub, Finset.sum_sub_distrib]
        exact congrArg₂ (· - ·)
          (q.sum_finsupport_smul_eq_finsum (x₀ := x₀) (fun k y => b k j y.val))
          (q.sum_finsupport_smul_eq_finsum (x₀ := x₀) (fun k y => b k i y.val))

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
      ∀ i j x, x ∈ U i → x ∈ U j → b i j x = w j x - w i x :=
  exists_smoothCechOnePrimitive_on_open isOpen_univ U hOpen (fun _ => subset_univ _)
    (fun x _ => hCover x) b hb hCocycle

end

end Uniruledness.AbelianCover
