import Uniruledness.AbelianCover.CubicRootEtale
import Mathlib.Analysis.Complex.Basic

/-!
# Ordinary complex points of a cubic root algebra over a chart
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- A complex point on the cubic chart is a base point and compatible
complex values of the three cubic coordinates. -/
abbrev cubicChartComplexEvaluations (b : Fin 3 → A) :=
  {e : (A →ₐ[ℂ] ℂ) × (Fin 3 → ℂ) // ∀ i, e.2 i ^ 3 = e.1 (b i)}

private def cubicChartEvaluationData (b : Fin 3 → A)
    (f : CubicRootAlgebra b →ₐ[ℂ] ℂ) : cubicChartComplexEvaluations b :=
  ⟨(f.comp (IsScalarTower.toAlgHom ℂ A (CubicRootAlgebra b)), (fun i => f (cubicRoot b i))),
    fun i => by rw [← map_pow, cubicRoot_cube] <;> rfl⟩

private def cubicChartEvaluationFromData (b : Fin 3 → A) (q : cubicChartComplexEvaluations b) :
    CubicRootAlgebra b →ₐ[ℂ] ℂ := by
  let e := q.val.1
  letI : Algebra A ℂ := e.toRingHom.toAlgebra
  letI : IsScalarTower ℂ A ℂ := IsScalarTower.of_algebraMap_eq (fun c => (e.commutes c).symm)
  exact (cubicRootLift b q.val.2 q.property).restrictScalars ℂ

set_option maxHeartbeats 6300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The points of the actual cubic root algebra are exactly the
solutions of its three equations over the chosen base point. -/
def cubicChartComplexEvaluationsEquiv (b : Fin 3 → A) :
    (CubicRootAlgebra b →ₐ[ℂ] ℂ) ≃ cubicChartComplexEvaluations b where
  toFun := cubicChartEvaluationData b
  invFun := cubicChartEvaluationFromData b
  left_inv f := by
    let q := cubicChartEvaluationData b f
    let e := q.val.1
    letI : Algebra A ℂ := e.toRingHom.toAlgebra
    letI : IsScalarTower ℂ A ℂ := IsScalarTower.of_algebraMap_eq (fun c => (e.commutes c).symm)
    let g : CubicRootAlgebra b →ₐ[A] ℂ :=
      { toRingHom := f.toRingHom
        commutes' := fun _ => rfl }
    have h : cubicRootLift b q.val.2 q.property = g := by
      apply cubicRootHom_ext
      intro i
      rw [cubicRootLift_root]
      rfl
    exact congrArg (AlgHom.restrictScalars ℂ) h
  right_inv q := by
    let e := q.val.1
    letI : Algebra A ℂ := e.toRingHom.toAlgebra
    letI : IsScalarTower ℂ A ℂ := IsScalarTower.of_algebraMap_eq (fun c => (e.commutes c).symm)
    let g := cubicRootLift b q.val.2 q.property
    apply Subtype.ext
    apply Prod.ext
    · apply AlgHom.ext
      intro a
      exact g.commutes a
    · funext i
      exact cubicRootLift_root b q.val.2 q.property i

end

end Uniruledness.AbelianCover
