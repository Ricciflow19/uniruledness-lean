import Uniruledness.AppendixA.ChowBasis
import Uniruledness.AppendixA.GeometricCubic

/-!
# Degree in the fan presentation

The cubic computed in the paper is the degree of multiplication in the
integral fan quotient. The normalization is the product of the three
boundary classes at the cone `(2, 3, 5)`.
-/

namespace Uniruledness.AppendixA

/-- The class in the fan quotient with coordinates in `P, Q, H`. -/
noncomputable def chowClass (u : Ray) : FanChowRing :=
  (u.x : FanChowRing) * chowGenerator 0 + (u.y : FanChowRing) * chowGenerator 1 +
    (u.z : FanChowRing) * chowGenerator 2

theorem chowClass_mul_triple (u v w : Ray) :
    chowClass u * chowClass v * chowClass w =
      (appendixACubicIntersections.degree u v w : FanChowRing) * chowBasisElement 7 := by
  let p := chowGenerator 0
  let q := chowGenerator 1
  let h := chowGenerator 2
  have r : ReducedChowRelations p q h := chowGenerator_relations.reduced
  let ux : FanChowRing := u.x
  let uy : FanChowRing := u.y
  let uz : FanChowRing := u.z
  let vx : FanChowRing := v.x
  let vy : FanChowRing := v.y
  let vz : FanChowRing := v.z
  let wx : FanChowRing := w.x
  let wy : FanChowRing := w.y
  let wz : FanChowRing := w.z
  let pp := ux * vx
  let pq := ux * vy + uy * vx
  let ph := ux * vz + uz * vx
  let qq := uy * vy
  let qh := uy * vz + uz * vy
  let hh := uz * vz
  have hd :
      (appendixACubicIntersections.degree u v w : FanChowRing) =
        (pq + ph + 2 * qq + 2 * qh + 2 * hh) * wx +
        (pp + 2 * pq + 2 * ph + 4 * qq + 4 * qh + 4 * hh) * wy +
        (pp + 2 * pq + 2 * ph + 4 * qq + 4 * qh + 3 * hh) * wz := by
    simp [appendixACubicIntersections, CubicIntersections.degree, CubicIntersections.pair, Ray.dot,
      pp, pq, ph, qq, qh, hh, ux, uy, uz, vx, vy, vz, wx, wy, wz]
  change (ux * p + uy * q + uz * h) * (vx * p + vy * q + vz * h) * (wx * p + wy * q + wz * h) =
    (appendixACubicIntersections.degree u v w : FanChowRing) * (p * p * h)
  rw [hd]
  linear_combination (pp * wx) * r.ppp + (pq * wx + pp * wy) * r.ppq +
    (qq * wx + pq * wy) * r.pqq + (qh * wx + ph * wy + pq * wz) * r.pqh +
    (hh * wx + ph * wz) * r.phh + (qq * wy) * r.qqq + (qh * wy + qq * wz) * r.qqh +
    (hh * wy + qh * wz) * r.qhh + (hh * wz) * r.hhh

theorem chowDegree_class_triple (u v w : Ray) :
    chowDegree (chowClass u * chowClass v * chowClass w) = appendixACubicIntersections.degree u v w := by
  rw [chowClass_mul_triple, ← zsmul_eq_mul, map_zsmul, chowDegree_top, zsmul_eq_mul, mul_one]
  rfl

theorem chowBoundary_normalization :
    chowClass (boundaryClass 2) * chowClass (boundaryClass 3) * chowClass (boundaryClass 5) =
      chowBasisElement 7 := by
  rw [chowClass_mul_triple]
  have h : appendixACubicIntersections.degree (boundaryClass 2) (boundaryClass 3) (boundaryClass 5) = 1 :=
    appendixACubicIntersections_satisfyRelations.d235
  rw [h, Int.cast_one, one_mul]

theorem chowDegree_boundary_wall (R : Type*) [CommRing R] [IsDomain R] (w : WallIndex) (a : Fin 6) :
    chowDegree (chowClass (boundaryClass (indexedWall w).1) *
      chowClass (boundaryClass (indexedWall w).2) * chowClass (boundaryClass a)) =
      wallBoundaryDegree R w a := by
  rw [chowDegree_class_triple, boundaryCubic_eq_wallDegree R]

theorem chowDegree_hSquared_boundaries :
    (List.finRange 6).map (fun a =>
      chowDegree (chowClass (boundaryClass 5) * chowClass (boundaryClass 5) * chowClass (boundaryClass a))) =
      [0, 1, 2, 1, 1, 3] := by
  simp only [chowDegree_class_triple]
  exact hSquaredBoundaryDegrees _ appendixACubicIntersections_satisfyRelations

theorem chowDegree_threeL_boundaryZero_squared :
    chowDegree (chowClass threeL * chowClass (boundaryClass 0) * chowClass (boundaryClass 0)) = 6 := by
  rw [chowDegree_class_triple]
  exact threeLBoundaryZeroSquared _ appendixACubicIntersections_satisfyRelations

end Uniruledness.AppendixA
