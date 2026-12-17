import Mathlib.LinearAlgebra.Isomorphisms
import Uniruledness.AbelianCover.DiagonalResidueSequence
import Uniruledness.AbelianCover.MixedChartRamification

/-!
# Relative differentials on transverse cubic charts
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential TensorProduct

universe u

noncomputable section

section CubicCoordinates

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Jacobi–Zariski cokernel in transverse cubic coordinates is the
product of quotients by the diagonal entries of the cotangent matrix. -/
def cubicCotangentInCoordinates_relativeEquiv
    (J : Finset (Fin 3)) (r : Fin 3 → A) (w : Fin 3 → B)
    (a : Module.Basis (Fin 3) A Ω[A⁄k]) (b : Module.Basis (Fin 3) B Ω[B⁄k])
    (ha : ∀ j, a j = D k A (r j)) (hb : ∀ j, b j = D k B (w j))
    (h : ∀ j, algebraMap A B (r j) = if j ∈ J then w j ^ 3 else w j) :
    Ω[B⁄A] ≃ₗ[B] (∀ j : Fin 3, B ⧸ Ideal.span {if j ∈ J then (3 : B) * w j ^ 2 else 1}) := by
  let c (j : Fin 3) := if j ∈ J then (3 : B) * w j ^ 2 else 1
  let p := mapBaseChange k A B
  let e₀ := (a.baseChange B).equivFun
  let e₁ := b.equivFun
  have hDiag (x : B ⊗[A] Ω[A⁄k]) : e₁ (p x) = diagonalEquationMap c (e₀ x) := by
    have hRep := LinearMap.toMatrix_mulVec_repr (a.baseChange B) b p x
    dsimp only [p] at hRep
    rw [cubicCotangentInCoordinates_matrix J r w a b ha hb h] at hRep
    funext j
    change e₁ (p x) j = c j * e₀ x j
    simp only [e₀, e₁, Module.Basis.equivFun_apply]
    exact (congrFun hRep j).symm.trans (Matrix.mulVec_diagonal c _ j)
  let f := map k A B B
  let g := (diagonalResidueMap c).comp e₁.toLinearMap
  have hKer : f.ker = g.ker := by
    ext x
    change f x = 0 ↔ diagonalResidueMap c (e₁ x) = 0
    constructor
    · intro hx
      obtain ⟨v, hv⟩ := (exact_mapBaseChange_map k A B x).mp hx
      exact (diagonalResidue_exact c (e₁ x)).mpr ⟨e₀ v, by rw [← hDiag v, hv]⟩
    · intro hx
      obtain ⟨z, hz⟩ := (diagonalResidue_exact c (e₁ x)).mp hx
      exact (exact_mapBaseChange_map k A B x).mpr
        ⟨e₀.symm z, e₁.injective (by rw [hDiag, e₀.apply_symm_apply, hz])⟩
  exact (f.quotKerEquivOfSurjective (map_surjective k A B)).symm ≪≫ₗ
    Submodule.quotEquivOfEq f.ker g.ker hKer ≪≫ₗ
    g.quotKerEquivOfSurjective ((diagonalResidueMap_surjective c).comp e₁.surjective)

end CubicCoordinates

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a mixed chart of the normalization, the inactive entries are
units and each active branch contributes its squared root equation. -/
theorem mixedChartRelativeCotangent_equiv (a r : Fin 3 → A) (J : Finset (Fin 3))
    (hr : ∀ j ∈ J, r j = a j) (hUnit : ∀ j ∉ J, IsUnit (a j)) (h3 : IsUnit (3 : A))
    [Etale (cubeChartCoordinateMap k A r)] :
    let P := CubicRootAlgebra a
    Nonempty (Ω[P⁄A] ≃ₗ[P]
      (∀ j : Fin 3, P ⧸ Ideal.span {if j ∈ J then (3 : P) * (cubicRoot a j) ^ 2 else 1})) := by
  let P := CubicRootAlgebra a
  let w := mixedChartAffineCoordinates A a r J
  have he := mixedChartToAffineSpace_etale k A a r J hr hUnit h3
  rw [mixedChartToAffineSpace_eq_coordinateMap] at he
  letI : Etale (cubeChartCoordinateMap k P w) := he
  obtain ⟨b₀, hb₀⟩ := exists_etaleCoordinateDifferentialBasis k A r
  obtain ⟨b₁, hb₁⟩ := exists_etaleCoordinateDifferentialBasis k P w
  have hPower (j : Fin 3) : algebraMap A P (r j) = if j ∈ J then w j ^ 3 else w j := by
    by_cases hj : j ∈ J
    · simp [P, w, mixedChartAffineCoordinates, hj, hr j hj, cubicRoot_cube]
    · simp [P, w, mixedChartAffineCoordinates, hj]
  have hDiag : (fun j => if j ∈ J then (3 : P) * w j ^ 2 else 1) =
      fun j => if j ∈ J then (3 : P) * (cubicRoot a j) ^ 2 else 1 := by
    funext j
    by_cases hj : j ∈ J <;> simp [w, mixedChartAffineCoordinates, hj]
  change Nonempty (Ω[P⁄A] ≃ₗ[P]
    (∀ j : Fin 3, P ⧸ Ideal.span {if j ∈ J then (3 : P) * (cubicRoot a j) ^ 2 else 1}))
  let E := cubicCotangentInCoordinates_relativeEquiv J r w b₀ b₁ hb₀ hb₁ hPower
  let q (j : Fin 3) := (Ideal.quotientEquivAlgOfEq P
    (congrArg (fun c : P => Ideal.span {c}) (congrFun hDiag j))).toLinearEquiv
  exact ⟨E.trans (LinearEquiv.piCongrRight q)⟩

end

end Uniruledness.AbelianCover
