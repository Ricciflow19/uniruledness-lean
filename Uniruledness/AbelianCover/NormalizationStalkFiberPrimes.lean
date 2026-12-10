import Uniruledness.AbelianCover.AffineOpenResidueDegree
import Uniruledness.AbelianCover.NormalizationAffineStalkModel
import Uniruledness.AbelianCover.PrimesOverAlgebraEquiv

/-!
# The primes of the semilocal normalization and the points of the actual fiber
-/

namespace Uniruledness.AbelianCover

open Algebra AlgebraicGeometry IsLocalRing
open scoped TensorProduct

universe u

noncomputable section

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L]
variable [Algebra X.functionField L] [FiniteDimensional X.functionField L]
variable {U : X.Opens} (hU : IsAffineOpen U) (q : Spec Γ(X, U))

private abbrev n := fieldNormalizationMap X L
private abbrev B := Γ(fieldNormalization X L, n X L ⁻¹ᵁ U)
private abbrev R := X.presheaf.stalk (hU.fromSpec q)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The primes of the affine normalization over the chosen point
identify with those over the maximal ideal in the normalized base stalk. -/
def normalizationAffineStalkPrimesOverEquiv :
    letI : Algebra Γ(X, U) (B X L (U := U)) := ((n X L).app U).hom.toAlgebra
    letI : Algebra (R X hU q) L :=
      ((algebraMap X.functionField L).comp (algebraMap (R X hU q) X.functionField)).toAlgebra
    q.asIdeal.primesOver (B X L (U := U)) ≃
      (maximalIdeal (R X hU q)).primesOver (integralClosure (R X hU q) L) := by
  let A := Γ(X, U)
  let C₀ := B X L (U := U)
  let T := R X hU q
  letI : Algebra A C₀ := ((n X L).app U).hom.toAlgebra
  letI : Algebra A T := (X.presheaf.germ U (hU.fromSpec q) (affineOpen_fromSpec_mem hU q)).hom.toAlgebra
  letI : Algebra T L := ((algebraMap X.functionField L).comp (algebraMap T X.functionField)).toAlgebra
  letI : IsLocalization.AtPrime T q.asIdeal := affineOpenStalk_isLocalization hU q
  let C := C₀ ⊗[A] T
  letI : Algebra T C := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower A T C := Algebra.TensorProduct.right_isScalarTower
  letI : IsLocalization (algebraMapSubmonoid C₀ q.asIdeal.primeCompl) C :=
    IsLocalization.tensor T q.asIdeal.primeCompl
  exact (localizedPrimesOverEquiv q.asIdeal T C).toEquiv.trans
    (algEquivPrimesOverEquiv (normalizationAffineBaseStalkModel X L U hU q) (maximalIdeal T))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The correspondence with the primes of the normalized stalk
preserves the weights in the norm formula. -/
theorem normalizationAffineStalkPrimesOverEquiv_inertiaDeg :
    letI : Algebra Γ(X, U) (B X L (U := U)) := ((n X L).app U).hom.toAlgebra
    letI : Algebra (R X hU q) L :=
      ((algebraMap X.functionField L).comp (algebraMap (R X hU q) X.functionField)).toAlgebra
    ∀ P : q.asIdeal.primesOver (B X L (U := U)),
      (normalizationAffineStalkPrimesOverEquiv X L hU q P).1.inertiaDeg (R X hU q) =
        P.1.inertiaDeg Γ(X, U) := by
  let A := Γ(X, U)
  let C₀ := B X L (U := U)
  let T := R X hU q
  letI : Algebra A C₀ := ((n X L).app U).hom.toAlgebra
  letI : Algebra A T := (X.presheaf.germ U (hU.fromSpec q) (affineOpen_fromSpec_mem hU q)).hom.toAlgebra
  letI : Algebra T L := ((algebraMap X.functionField L).comp (algebraMap T X.functionField)).toAlgebra
  letI : IsLocalization.AtPrime T q.asIdeal := affineOpenStalk_isLocalization hU q
  let C := C₀ ⊗[A] T
  letI : Algebra T C := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower A T C := Algebra.TensorProduct.right_isScalarTower
  letI : IsLocalization (algebraMapSubmonoid C₀ q.asIdeal.primeCompl) C :=
    IsLocalization.tensor T q.asIdeal.primeCompl
  intro P
  let Q := localizedPrimesOverEquiv q.asIdeal T C P
  exact (algEquivPrimesOverEquiv_inertiaDeg (normalizationAffineBaseStalkModel X L U hU q)
    (maximalIdeal T) Q).trans (localizedPrimesOverEquiv_inertiaDeg q.asIdeal T C P)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized stalk primes are exactly the points of the
actual normalization fiber and carry its scheme residue degrees. -/
theorem normalizationStalkFiber_exists_weightedEquiv :
    let T := R X hU q
    letI : Algebra T L := ((algebraMap X.functionField L).comp (algebraMap T X.functionField)).toAlgebra
    ∃ e : (maximalIdeal T).primesOver (integralClosure T L) ≃ (n X L).fiber (hU.fromSpec q),
      ∀ P, P.1.inertiaDeg T = (n X L).residueDegree ((n X L).fiberι (hU.fromSpec q) (e P)) := by
  let T := R X hU q
  let f := n X L
  letI : Algebra T L := ((algebraMap X.functionField L).comp (algebraMap T X.functionField)).toAlgebra
  letI : Algebra Γ(X, U) (B X L (U := U)) := (f.app U).hom.toAlgebra
  let hV := hU.preimage f
  let E := normalizationAffineStalkPrimesOverEquiv X L hU q
  refine ⟨E.symm.trans (affineFiberPrimesOverEquiv f hU hV q), ?_⟩
  intro P
  let Q := E.symm P
  have he := normalizationAffineStalkPrimesOverEquiv_inertiaDeg X L hU q Q
  change (E (E.symm P)).1.inertiaDeg T = Q.1.inertiaDeg Γ(X, U) at he
  rw [E.apply_symm_apply] at he
  change P.1.inertiaDeg T = f.residueDegree (f.fiberι (hU.fromSpec q) (affineFiberPrimesOverEquiv f hU hV q Q))
  rw [affineFiberPrimesOverEquiv_fiberι, affineOpen_residueDegree_eq_inertiaDeg f hU hV]
  exact he

end

end Uniruledness.AbelianCover
