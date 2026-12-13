import Uniruledness.AbelianCover.DenseHolomorphicExtension
import Uniruledness.AbelianCover.HolomorphicCechOneOnPuncturedProduct

/-!
# Global extension of locally holomorphic hypersurface data
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option maxHeartbeats 9900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Local lifts of hypersurface data extend across a toric coordinate
open when vanishing holomorphic functions are divisible by the
defining equation there. -/
theorem exists_holomorphic_hypersurface_extension_puncturedProduct
    (J : Finset (Fin 3)) {D b : V → ℂ}
    (hD : DifferentiableOn ℂ D (puncturedCoordinates J)) (hDense : Dense {x | D x ≠ 0})
    (hDivide : ∀ U : Set V, IsOpen U → U ⊆ puncturedCoordinates J → ∀ f : V → ℂ,
      DifferentiableOn ℂ f U → (∀ x ∈ U, D x = 0 → f x = 0) →
      ∃ d : V → ℂ, DifferentiableOn ℂ d U ∧ EqOn f (fun x => D x * d x) U)
    (hLift : ∀ x ∈ puncturedCoordinates J, ∃ (U : Set V) (f : V → ℂ),
      IsOpen U ∧ x ∈ U ∧ U ⊆ puncturedCoordinates J ∧ DifferentiableOn ℂ f U ∧
        EqOn f b (U ∩ {x | D x = 0})) :
    ∃ g : V → ℂ, DifferentiableOn ℂ g (puncturedCoordinates J) ∧
      EqOn g b (puncturedCoordinates J ∩ {x | D x = 0}) := by
  classical
  let S := puncturedCoordinates J
  choose U f hOpen hMem hSub hF hLiftEq using fun x : S => hLift x.val x.property
  have hDiff (i j : S) : DifferentiableOn ℂ (fun x => f j x - f i x) (U i ∩ U j) :=
    ((hF j).mono inter_subset_right).sub ((hF i).mono inter_subset_left)
  have hZero (i j : S) (x : V) (hx : x ∈ U i ∩ U j) (hDz : D x = 0) :
      f j x - f i x = 0 := by
    rw [hLiftEq j ⟨hx.2, hDz⟩, hLiftEq i ⟨hx.1, hDz⟩, sub_self]
  choose q hQ hEq using fun i j => hDivide (U i ∩ U j) ((hOpen i).inter (hOpen j))
    (inter_subset_left.trans (hSub i)) (fun x => f j x - f i x) (hDiff i j) (hZero i j)
  have hCoc (i j k : S) (x : V) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
      q i k x = q i j x + q j k x := by
    let W := U i ∩ U j ∩ U k
    have hWOpen : IsOpen W := ((hOpen i).inter (hOpen j)).inter (hOpen k)
    have h₁ : DifferentiableOn ℂ (q i k) W := (hQ i k).mono (fun _ hy => ⟨hy.1.1, hy.2⟩)
    have h₂ : DifferentiableOn ℂ (fun y => q i j y + q j k y) W :=
      ((hQ i j).mono (show W ⊆ U i ∩ U j from inter_subset_left)).add
        ((hQ j k).mono (show W ⊆ U j ∩ U k from fun _ hy => ⟨hy.1.2, hy.2⟩))
    apply continuousOn_eqOn_of_dense hDense hWOpen h₁.continuousOn h₂.continuousOn _ ⟨⟨hi, hj⟩, hk⟩
    intro y hy
    apply mul_left_cancel₀ hy.2
    rw [mul_add,
      ← show f k y - f i y = D y * q i k y from hEq i k ⟨hy.1.1.1, hy.1.2⟩,
      ← show f j y - f i y = D y * q i j y from hEq i j hy.1.1,
      ← show f k y - f j y = D y * q j k y from hEq j k ⟨hy.1.1.2, hy.1.2⟩]
    abel
  obtain ⟨v, hv, hvEq⟩ := exists_holomorphicCechOnePrimitive_puncturedProduct J U hOpen hSub
    (fun x hx => ⟨⟨x, hx⟩, hMem ⟨x, hx⟩⟩) q hQ hCoc
  let g₀ (i : S) (x : V) := f i x - D x * v i x
  have hg₀ (i : S) : DifferentiableOn ℂ (g₀ i) (U i) := (hF i).sub ((hD.mono (hSub i)).mul (hv i))
  have hAgree (i j : S) (x : V) (hi : x ∈ U i) (hj : x ∈ U j) : g₀ i x = g₀ j x := by
    have h : f j x - f i x = D x * q i j x := hEq i j ⟨hi, hj⟩
    rw [hvEq i j x hi hj, mul_sub] at h
    change f i x - D x * v i x = f j x - D x * v j x
    calc
      f i x - D x * v i x = f j x - (f j x - f i x) - D x * v i x := by abel
      _ = f j x - D x * v j x := by rw [h]; abel
  let g (x : V) := if hx : x ∈ S then g₀ ⟨x, hx⟩ x else 0
  have hLocal (i : S) : EqOn g (g₀ i) (U i) := by
    intro x hx
    rw [show g x = _ from dite_eq_left (hSub i hx)]
    exact hAgree ⟨x, hSub i hx⟩ i x (hMem ⟨x, hSub i hx⟩) hx
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    let i : S := ⟨x, hx⟩
    have hi : x ∈ U i := hMem i
    exact (((hg₀ i x hi).differentiableAt ((hOpen i).mem_nhds hi)).congr_of_eventuallyEq
      (((hOpen i).eventually_mem hi).mono (hLocal i))).differentiableWithinAt
  · intro x hx
    let i : S := ⟨x, hx.1⟩
    have hi : x ∈ U i := hMem i
    rw [hLocal i hi]
    change f i x - D x * v i x = b x
    have hx₀ : D x = 0 := hx.2
    rw [hx₀, zero_mul, sub_zero]
    exact hLiftEq i ⟨hi, hx.2⟩

end

end Uniruledness.AbelianCover
