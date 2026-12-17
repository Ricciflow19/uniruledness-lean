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
  change ∀ P : q.asIdeal.primesOver C₀, _
  intro P
  let Q := localizedPrimesOverEquiv q.asIdeal T C P
  exact (algEquivPrimesOverEquiv_inertiaDeg (normalizationAffineBaseStalkModel X L U hU q)
    (maximalIdeal T) Q).trans (localizedPrimesOverEquiv_inertiaDeg q.asIdeal T C P)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized stalk primes are exactly the points of the actual normalization fiber. -/
def normalizationStalkFiberEquiv :
    let T := R X hU q
    letI : Algebra T L := ((algebraMap X.functionField L).comp (algebraMap T X.functionField)).toAlgebra
    (maximalIdeal T).primesOver (integralClosure T L) ≃ (n X L).fiber (hU.fromSpec q) := by
  let T := R X hU q
  let f := n X L
  letI : Algebra T L := ((algebraMap X.functionField L).comp (algebraMap T X.functionField)).toAlgebra
  letI : Algebra Γ(X, U) (B X L (U := U)) := (f.app U).hom.toAlgebra
  let hV := hU.preimage f
  let E := normalizationAffineStalkPrimesOverEquiv X L hU q
  exact E.symm.trans (affineFiberPrimesOverEquiv f hU hV q)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A prime of the normalized stalk carries the residue degree of the corresponding fiber point. -/
theorem normalizationStalkFiberEquiv_inertiaDeg :
    let T := R X hU q
    letI : Algebra T L := ((algebraMap X.functionField L).comp (algebraMap T X.functionField)).toAlgebra
    ∀ P : (maximalIdeal T).primesOver (integralClosure T L),
      P.1.inertiaDeg T = (n X L).residueDegree
        ((n X L).fiberι (hU.fromSpec q) (normalizationStalkFiberEquiv X L hU q P)) := by
  let T := R X hU q
  let f := n X L
  letI : Algebra T L := ((algebraMap X.functionField L).comp (algebraMap T X.functionField)).toAlgebra
  letI : Algebra Γ(X, U) (B X L (U := U)) := (f.app U).hom.toAlgebra
  let hV := hU.preimage f
  let E := normalizationAffineStalkPrimesOverEquiv X L hU q
  change ∀ P : (maximalIdeal T).primesOver (integralClosure T L), _
  intro P
  let Q := E.symm P
  have he := normalizationAffineStalkPrimesOverEquiv_inertiaDeg X L hU q Q
  change (E (E.symm P)).1.inertiaDeg T = Q.1.inertiaDeg Γ(X, U) at he
  rw [E.apply_symm_apply] at he
  change P.1.inertiaDeg T = f.residueDegree (f.fiberι (hU.fromSpec q) (affineFiberPrimesOverEquiv f hU hV q Q))
  rw [affineFiberPrimesOverEquiv_fiberι, affineOpen_residueDegree_eq_inertiaDeg f hU hV]
  exact he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local ring of a normalization point is the corresponding
prime localization of the integral closure of the base stalk. -/
theorem normalizationAffineStalk_exists_localEquiv :
    let A := Γ(X, U)
    let V := n X L ⁻¹ᵁ U
    let N := fieldNormalization X L
    let B₀ := Γ(N, V)
    let T := R X hU q
    letI : Algebra A B₀ := ((n X L).app U).hom.toAlgebra
    letI : Algebra A T := (X.presheaf.germ U (hU.fromSpec q) (affineOpen_fromSpec_mem hU q)).hom.toAlgebra
    letI : Algebra T L := ((algebraMap X.functionField L).comp (algebraMap T X.functionField)).toAlgebra
    ∀ P : q.asIdeal.primesOver B₀,
      let Q := (normalizationAffineStalkPrimesOverEquiv X L hU q P).1
      let hV := hU.preimage (n X L)
      let z : Spec B₀ := ⟨P.1, P.2.1⟩
      let y := hV.fromSpec z
      let D := integralClosure T L
      ∃ e : N.presheaf.stalk y ≃+* Localization.AtPrime Q,
        ∀ b : B₀, e (N.presheaf.germ V y (affineOpen_fromSpec_mem hV z) b) =
          algebraMap D (Localization.AtPrime Q)
            (normalizationAffineBaseStalkModel X L U hU q (algebraMap B₀ (B₀ ⊗[A] T) b)) := by
  let A := Γ(X, U)
  let V := n X L ⁻¹ᵁ U
  let N := fieldNormalization X L
  let B₀ := Γ(N, V)
  let T := R X hU q
  letI : Algebra A B₀ := ((n X L).app U).hom.toAlgebra
  letI : Algebra A T := (X.presheaf.germ U (hU.fromSpec q) (affineOpen_fromSpec_mem hU q)).hom.toAlgebra
  letI : Algebra T L := ((algebraMap X.functionField L).comp (algebraMap T X.functionField)).toAlgebra
  letI : IsLocalization.AtPrime T q.asIdeal := affineOpenStalk_isLocalization hU q
  let C := B₀ ⊗[A] T
  letI : Algebra T C := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower A T C := Algebra.TensorProduct.right_isScalarTower
  letI : IsLocalization (algebraMapSubmonoid B₀ q.asIdeal.primeCompl) C :=
    IsLocalization.tensor T q.asIdeal.primeCompl
  let hV := hU.preimage (n X L)
  let D := integralClosure T L
  let d := normalizationAffineBaseStalkModel X L U hU q
  change ∀ P : q.asIdeal.primesOver B₀, _
  intro P
  let z : Spec B₀ := ⟨P.1, P.2.1⟩
  let y := hV.fromSpec z
  let P' := localizedPrimesOverEquiv q.asIdeal T C P
  let Q := (algEquivPrimesOverEquiv d (maximalIdeal T) P').1
  letI : Algebra B₀ (N.presheaf.stalk y) :=
    (N.presheaf.germ V y (affineOpen_fromSpec_mem hV z)).hom.toAlgebra
  let e₁ := affineOpenStalkAlgEquivLocalization hV z
  let e₂ := localizedPrimesOverLocalRingEquiv q.asIdeal T C P
  let e₃ := algEquivPrimesOverLocalRingEquiv d (maximalIdeal T) P'
  refine ⟨(e₁.trans e₂).toRingEquiv.trans e₃.toRingEquiv, ?_⟩
  intro b
  change e₃ (e₂ (e₁ (N.presheaf.germ V y (affineOpen_fromSpec_mem hV z) b))) =
    algebraMap D (Localization.AtPrime Q) (d (algebraMap B₀ C b))
  rw [show e₁ (N.presheaf.germ V y (affineOpen_fromSpec_mem hV z) b) =
    algebraMap B₀ (Localization.AtPrime P.1) b from e₁.commutes b, e₂.commutes,
    IsScalarTower.algebraMap_apply B₀ C (Localization.AtPrime P'.1)]
  have hQ : P'.1 = Q.comap d.toRingHom :=
    congrArg (fun I : (maximalIdeal T).primesOver C => I.1)
      ((algEquivPrimesOverEquiv d (maximalIdeal T)).left_inv P').symm
  exact Localization.localRingHom_to_map P'.1 Q d.toRingHom hQ (algebraMap B₀ C b)

end

end Uniruledness.AbelianCover
