import Uniruledness.AbelianCover.FiniteTypeCurveTranscendenceDimension
import Uniruledness.AbelianCover.ToricAffineLineThroughClosedPoint

/-!
# Dimension of closed points on integral finite-type schemes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K]

/-- Every maximal ideal of an n-variable polynomial ring over a
field has height n. -/
theorem mvPolynomial_maximal_height (n : ℕ) (p : Ideal (MvPolynomial (Fin n) K)) [p.IsMaximal] :
    p.height = n := by
  induction n with
  | zero =>
      let E := MvPolynomial.isEmptyAlgEquiv K (Fin 0)
      let q := p.map E.toRingEquiv
      letI : q.IsMaximal := Ideal.map_isMaximal_of_equiv E.toRingEquiv
      letI : q.IsPrime := inferInstance
      have hq : (q.height : WithBot ℕ∞) ≤ 0 := by
        rw [← (ringKrullDimZero_iff_ringKrullDim_eq_zero (R := K)).mp inferInstance]
        exact Ideal.height_le_ringKrullDim_of_isPrime
      have hq' : q.height = 0 := by
        apply le_antisymm _ bot_le
        exact WithBot.coe_le_coe.mp hq
      exact (E.toRingEquiv.height_map p).symm.trans hq'
  | succ n ih =>
      let R := MvPolynomial (Fin n) K
      let E := MvPolynomial.finSuccEquiv K n
      let q := p.map E.toRingEquiv
      letI : q.IsMaximal := Ideal.map_isMaximal_of_equiv E.toRingEquiv
      let P := Ideal.under R q
      letI : P.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing q
      letI : q.LiesOver P := ⟨rfl⟩
      have h := Polynomial.height_eq_height_add_one P q
      rw [ih P] at h
      calc
        p.height = q.height := (E.toRingEquiv.height_map p).symm
        _ = (n : ℕ∞) + 1 := h
        _ = (n+1 : ℕ) := by norm_cast

set_option maxHeartbeats 13000000 in
/-- A finite-type domain's transcendence degree is the height of
every closed point, by Noether normalization and going down. -/
theorem finiteTypeDomain_closedPoint_coheight_eq_trdeg
    (A : Type u) [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    (n : ℕ) (h : Algebra.trdeg K A = (n : Cardinal.{u}))
    (p : Spec (CommRingCat.of A)) (hp : IsClosed ({p} : Set (Spec (CommRingCat.of A)))) :
    coheight p = n := by
  letI : p.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hp
  obtain ⟨m,j,hj,hFinite⟩ := exists_finite_inj_algHom_of_fg K A
  let B := MvPolynomial (Fin m) K
  letI : Algebra B A := j.toRingHom.toAlgebra
  letI : Module.Finite B A := RingHom.finite_algebraMap.mp hFinite
  letI : Algebra.IsIntegral B A := inferInstance
  letI : Algebra.IsAlgebraic B A := inferInstance
  letI : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hj
  letI : IsScalarTower K B A := IsScalarTower.of_algebraMap_eq' (by
    ext x
    exact (j.commutes x).symm)
  have hTr := trdeg_add_eq K B (A := A)
  rw [trdeg_eq_zero (R := B) (A := A), add_zero, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin] at hTr
  have hm : m = n := by
    have hmC : (m : Cardinal.{u}) = n := by simpa using hTr.trans h
    exact_mod_cast hmC
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let q := Ideal.under B p.asIdeal
  letI : q.IsMaximal := Ideal.IsMaximal.under B p.asIdeal
  letI : q.IsPrime := inferInstance
  letI : p.asIdeal.LiesOver q := ⟨rfl⟩
  have hLower : q.height ≤ p.asIdeal.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q p.asIdeal]
    exact le_self_add
  have hq : q.height = m := mvPolynomial_maximal_height K m q
  have hBdim : ringKrullDim B = (m : WithBot ℕ∞) := by
    change ringKrullDim (MvPolynomial (Fin m) K) = _
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      (ringKrullDimZero_iff_ringKrullDim_eq_zero (R := K)).mp inferInstance,zero_add,Nat.card_fin]
  let f := Spec.map (CommRingCat.ofHom j.toRingHom)
  letI : IsFinite f := (IsFinite.SpecMap_iff _).mpr hFinite
  have hUpper := finiteSchemeMap_coheight_le f p
  have hdimq : coheight (f p) ≤ m := by
    rw [← idealHeight_eq_coheight]
    letI : (f p).asIdeal.IsPrime := (f p).isPrime
    exact WithBot.coe_le_coe.mp (Ideal.height_le_ringKrullDim_of_isPrime.trans hBdim.le)
  rw [← hm]
  apply le_antisymm (hUpper.trans hdimq)
  rw [← idealHeight_eq_coheight,← hq]
  exact hLower

/-- The dimension bound at every affine point follows from the
height bound at the maximal ideals containing it. -/
theorem finiteTypeDomain_point_coheight_le_trdeg
    (A : Type u) [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    (n : ℕ) (h : Algebra.trdeg K A = (n : Cardinal.{u}))
    (p : Spec (CommRingCat.of A)) : coheight p ≤ n := by
  obtain ⟨m,hm,hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  let q : Spec (CommRingCat.of A) := ⟨m,hm.isPrime⟩
  have hq : IsClosed ({q} : Set (Spec (CommRingCat.of A))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mpr hm
  have hHeight := finiteTypeDomain_closedPoint_coheight_eq_trdeg K A n h q hq
  rw [← idealHeight_eq_coheight] at hHeight ⊢
  exact (Ideal.height_mono hpm).trans hHeight.le

variable {X : Scheme.{u}} [IsIntegral X] (g : X ⟶ Spec (CommRingCat.of K))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonempty affine chart and the function field of its integral
scheme have the same ground-field transcendence degree. -/
theorem affineChart_trdeg_eq_functionField {A : CommRingCat.{u}} [IsDomain A]
    (j : Spec A ⟶ X) [IsOpenImmersion j] [Nonempty (Spec A)] :
    letI : Algebra K A := (Spec.preimage (j ≫ g)).hom.toAlgebra
    letI : Algebra K X.functionField := (genericPointGroundMap K g).toAlgebra
    Algebra.trdeg K A = Algebra.trdeg K X.functionField := by
  let F := X.functionField
  letI : Algebra K A := (Spec.preimage (j ≫ g)).hom.toAlgebra
  letI : Algebra K F := (genericPointGroundMap K g).toAlgebra
  letI : Algebra A F := (affineChartFunctionFieldMap j).hom.toAlgebra
  letI : IsFractionRing A F := affineChartFunctionFieldMap_isFractionRing j
  letI : IsScalarTower K A F :=
    IsScalarTower.of_algebraMap_eq' (affineChartFunctionFieldMap_ground K g j).symm
  letI : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic F (nonZeroDivisors A)
  have h := trdeg_add_eq K A (A := F)
  rw [trdeg_eq_zero (R := A) (A := F),add_zero] at h
  exact h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An integral finite-type scheme over a field has codimension at
most its function-field transcendence degree at every point, and
exactly that codimension at each closed point. -/
theorem integralFiniteTypeScheme_point_coheight_bounds [LocallyOfFiniteType g]
    (n : ℕ) (h : letI : Algebra K X.functionField := (genericPointGroundMap K g).toAlgebra
      Algebra.trdeg K X.functionField = (n : Cardinal.{u})) (x : X) :
    coheight x ≤ n ∧ (IsClosed ({x} : Set X) → coheight x = n) := by
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hRange : x ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hx
  obtain ⟨p,rfl⟩ := hRange
  let A := Γ(X,U)
  let j := hU.fromSpec
  letI : Nonempty U := ⟨⟨hU.fromSpec p,hx⟩⟩
  letI : Nonempty (Spec A) := ⟨p⟩
  letI : Algebra K A := (Spec.preimage (j ≫ g)).hom.toAlgebra
  have hLoc : LocallyOfFiniteType (Spec.map (Spec.preimage (j ≫ g))) := by
    rw [Spec.map_preimage]
    infer_instance
  letI : Algebra.FiniteType K A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hLoc)
  have hA : Algebra.trdeg K A = n := (affineChart_trdeg_eq_functionField K g j).trans h
  change coheight (j p) ≤ n ∧ _
  refine ⟨(coheight_eq_of_isOpenImmersion j).le.trans
      (finiteTypeDomain_point_coheight_le_trdeg K A n hA p),fun hClosed => ?_⟩
  have hpC : IsClosed ({p} : Set (Spec A)) := by
    have h' := hClosed.preimage j.continuous
    have he : j ⁻¹' {j p} = {p} := by
      ext y
      exact j.isOpenEmbedding.injective.eq_iff
    rwa [he] at h'
  exact (coheight_eq_of_isOpenImmersion j).trans
    (finiteTypeDomain_closedPoint_coheight_eq_trdeg K A n hA p hpC)

end

end Uniruledness.AbelianCover
