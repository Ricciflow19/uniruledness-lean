import Uniruledness.AppendixA.DivisorLattice

namespace Uniruledness.AppendixA

/-- The ten entries of a symmetric trilinear degree pairing in the basis P, Q, H. -/
structure CubicIntersections where
  ppp : Int
  ppq : Int
  pph : Int
  pqq : Int
  pqh : Int
  phh : Int
  qqq : Int
  qqh : Int
  qhh : Int
  hhh : Int

/-- The degrees obtained by intersecting two classes with P, Q, and H. -/
def CubicIntersections.pair (t : CubicIntersections) (u v : Ray) : Ray :=
  let pp := u.x * v.x
  let pq := u.x * v.y + u.y * v.x
  let ph := u.x * v.z + u.z * v.x
  let qq := u.y * v.y
  let qh := u.y * v.z + u.z * v.y
  let hh := u.z * v.z
  ⟨t.ppp * pp + t.ppq * pq + t.pph * ph + t.pqq * qq + t.pqh * qh + t.phh * hh,
   t.ppq * pp + t.pqq * pq + t.pqh * ph + t.qqq * qq + t.qqh * qh + t.qhh * hh,
   t.pph * pp + t.pqh * pq + t.phh * ph + t.qqh * qq + t.qhh * qh + t.hhh * hh⟩

def CubicIntersections.degree (t : CubicIntersections) (u v w : Ray) : Int :=
  (t.pair u v).dot w

def boundaryClass (i : Fin 6) : Ray := classCoordinates (boundaryDivisor i)

private theorem boundaryClass_zero : boundaryClass 0 = ⟨-2, 1, 0⟩ := by decide
private theorem boundaryClass_one : boundaryClass 1 = ⟨0, 1, -1⟩ := by decide
private theorem boundaryClass_two : boundaryClass 2 = ⟨1, 0, 0⟩ := by decide
private theorem boundaryClass_three : boundaryClass 3 = ⟨1, -1, 1⟩ := by decide
private theorem boundaryClass_four : boundaryClass 4 = ⟨1, -1, 1⟩ := by decide
private theorem boundaryClass_five : boundaryClass 5 = ⟨0, 0, 1⟩ := by decide

attribute [local simp] boundaryClass_zero boundaryClass_one boundaryClass_two
  boundaryClass_three boundaryClass_four boundaryClass_five

/-- The numerical relations in (42) and the normalization deg(D₂D₃D₅) = 1. -/
structure AppendixAChowRelations (t : CubicIntersections) : Prop where
  d01 : t.pair (boundaryClass 0) (boundaryClass 1) = ⟨0, 0, 0⟩
  d05 : t.pair (boundaryClass 0) (boundaryClass 5) = ⟨0, 0, 0⟩
  d12 : t.pair (boundaryClass 1) (boundaryClass 2) = ⟨0, 0, 0⟩
  d234 : t.degree (boundaryClass 2) (boundaryClass 3) (boundaryClass 4) = 0
  d345 : t.degree (boundaryClass 3) (boundaryClass 4) (boundaryClass 5) = 0
  d235 : t.degree (boundaryClass 2) (boundaryClass 3) (boundaryClass 5) = 1

/-- The intersection table determined by the relations and normalization. -/
def appendixACubicIntersections : CubicIntersections := ⟨0, 1, 1, 2, 2, 2, 4, 4, 4, 3⟩

theorem appendixACubicIntersections_satisfyRelations :
    AppendixAChowRelations appendixACubicIntersections := by
  constructor <;> decide

theorem cubicIntersectionTable (t : CubicIntersections) (h : AppendixAChowRelations t) :
    t = appendixACubicIntersections := by
  rcases t with ⟨ppp, ppq, pph, pqq, pqh, phh, qqq, qqh, qhh, hhh⟩
  have d01q := congrArg Ray.y h.d01
  have d05p := congrArg Ray.x h.d05
  have d05q := congrArg Ray.y h.d05
  have d05h := congrArg Ray.z h.d05
  have d12p := congrArg Ray.x h.d12
  have d12q := congrArg Ray.y h.d12
  have d12h := congrArg Ray.z h.d12
  have d234 := h.d234
  have d345 := h.d345
  have d235 := h.d235
  simp [CubicIntersections.pair] at d01q d05p d05q d05h d12p d12q d12h
  simp [CubicIntersections.degree, CubicIntersections.pair, Ray.dot] at d234 d345 d235
  unfold appendixACubicIntersections
  congr 1 <;> omega

private def basisP : Ray := ⟨1, 0, 0⟩
private def basisQ : Ray := ⟨0, 1, 0⟩
private def basisH : Ray := ⟨0, 0, 1⟩

/-- Equation (43), in the order D₀ through D₅. -/
theorem hSquaredBoundaryDegrees (t : CubicIntersections) (h : AppendixAChowRelations t) :
    (List.finRange 6).map (fun i => t.degree basisH basisH (boundaryClass i)) =
      [0, 1, 2, 1, 1, 3] := by
  rw [cubicIntersectionTable t h]
  decide

/-- The coordinates of 3L = 3Kₘ + 8H. -/
def threeL : Ray := classCoordinates (fun i => -3 + 8 * boundaryDivisor 5 i)

private theorem threeL_coordinates : threeL = ⟨-3, 0, 2⟩ := by decide

/-- Coefficients in the order x², xy, xz, y², yz, z². -/
def CubicIntersections.squareCoefficients (t : CubicIntersections) (l : Ray) : List Int :=
  [t.degree l basisP basisP, 2 * t.degree l basisP basisQ, 2 * t.degree l basisP basisH,
   t.degree l basisQ basisQ, 2 * t.degree l basisQ basisH, t.degree l basisH basisH]

/-- Equation (44) with the denominator cleared. -/
theorem threeLSquareCoefficients (t : CubicIntersections) (h : AppendixAChowRelations t) :
    t.squareCoefficients threeL = [2, 2, 2, 2, 4, 0] := by
  rw [cubicIntersectionTable t h]
  decide

theorem threeLSquareDegree (t : CubicIntersections) (h : AppendixAChowRelations t)
    (x y z : Int) :
    t.degree threeL ⟨x, y, z⟩ ⟨x, y, z⟩ =
      2 * (x * x + x * y + x * z + y * y + 2 * y * z) := by
  rw [cubicIntersectionTable t h, threeL_coordinates]
  simp [appendixACubicIntersections, CubicIntersections.degree, CubicIntersections.pair,
    Ray.dot] <;> grind

theorem threeLBoundaryZeroSquared (t : CubicIntersections) (h : AppendixAChowRelations t) :
    t.degree threeL (boundaryClass 0) (boundaryClass 0) = 6 := by
  rw [cubicIntersectionTable t h]
  decide

end Uniruledness.AppendixA
