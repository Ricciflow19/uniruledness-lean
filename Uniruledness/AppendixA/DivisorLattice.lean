import Lean
import Uniruledness.AppendixA

namespace Uniruledness.AppendixA

abbrev InvariantDivisor := Fin 6 → Int

private theorem valZero : (0 : Fin 6).val = 0 := rfl
private theorem valOne : (1 : Fin 6).val = 1 := rfl
private theorem valTwo : (2 : Fin 6).val = 2 := rfl
private theorem valThree : (3 : Fin 6).val = 3 := rfl
private theorem valFour : (4 : Fin 6).val = 4 := rfl
private theorem valFive : (5 : Fin 6).val = 5 := rfl

attribute [local simp] valThree valFour valFive

/-- The lattice map in the toric divisor sequence for the rays in (35). -/
def characterDivisor (m : Ray) : InvariantDivisor := fun i => (ray i).dot m

/-- The coordinates in the ordered basis `P, Q, H` of (37). -/
def classCoordinates (d : InvariantDivisor) : Ray :=
  ⟨-2 * d 0 + d 2 + d 3 + d 4, d 0 + d 1 - d 3 - d 4, -d 1 + d 3 + d 4 + d 5⟩

/-- Use `D₂`, `D₁ + D₅`, and `D₅` as representatives. -/
def liftCoordinates (p : Ray) : InvariantDivisor := fun i =>
  match i.val with
  | 1 => p.y
  | 2 => p.x
  | 5 => p.y + p.z
  | _ => 0

theorem classCoordinates_characterDivisor (m : Ray) :
    classCoordinates (characterDivisor m) = ⟨0, 0, 0⟩ := by
  unfold classCoordinates
  congr 1 <;> simp [characterDivisor, ray, Ray.dot, v0, v1, v2, v3, v4, v5] <;> omega

theorem classCoordinates_lift (p : Ray) : classCoordinates (liftCoordinates p) = p := by
  rcases p with ⟨x, y, z⟩
  unfold classCoordinates
  congr 1 <;> simp [liftCoordinates] <;> omega

private def residualCharacter (d : InvariantDivisor) : Ray :=
  ⟨d 0, d 2 - (classCoordinates d).x, d 3⟩

private theorem divisor_decomposition (d : InvariantDivisor) (i : Fin 6) :
    d i = liftCoordinates (classCoordinates d) i + characterDivisor (residualCharacter d) i := by
  have hi : i.val < 6 := i.isLt
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by
    omega
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
    simpa only [Fin.ext_iff, valZero, valOne, valTwo, valThree, valFour, valFive] using h
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [characterDivisor, ray, Ray.dot, v0, v1, v2, v3, v4, v5,
      liftCoordinates, residualCharacter, classCoordinates] <;> omega

/-- A divisor has zero coordinates precisely when it comes from a character. -/
theorem classCoordinates_eq_zero_iff (d : InvariantDivisor) :
    classCoordinates d = ⟨0, 0, 0⟩ ↔ ∃ m : Ray, characterDivisor m = d := by
  constructor
  · intro h
    refine ⟨residualCharacter d, funext fun i => ?_⟩
    have hzero : liftCoordinates ⟨0, 0, 0⟩ i = 0 := by
      unfold liftCoordinates
      split <;> rfl
    simpa [h, hzero] using (divisor_decomposition d i).symm
  · rintro ⟨m, rfl⟩
    exact classCoordinates_characterDivisor m

def boundaryDivisor (i : Fin 6) : InvariantDivisor := fun j => if i = j then 1 else 0

theorem boundaryClassCoordinates :
    (List.finRange 6).map (fun i => classCoordinates (boundaryDivisor i)) =
      [⟨-2, 1, 0⟩, ⟨0, 1, -1⟩, ⟨1, 0, 0⟩, ⟨1, -1, 1⟩, ⟨1, -1, 1⟩, ⟨0, 0, 1⟩] := by
  decide

theorem canonicalDivisorCoordinates : classCoordinates (fun _ => -1) = ⟨-1, 0, -2⟩ := by
  decide

end Uniruledness.AppendixA
