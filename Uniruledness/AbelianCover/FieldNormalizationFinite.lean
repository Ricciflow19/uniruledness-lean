import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Uniruledness.AbelianCover.FieldNormalization

/-!
# Finiteness of the relative normalization on a normal affine open
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

variable (X : Scheme.{u}) [IsIntegral X]
variable (L : Type u) [Field L] [Algebra X.functionField L]

private theorem genericPoint_mem_nonempty (U : X.Opens) [Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)

private theorem extensionGenericMap_closedPoint_mem (U : X.Opens) [Nonempty U] :
    extensionGenericMap X L (IsLocalRing.closedPoint L) ∈ U := by
  have h := extensionGenericMap_apply X L (IsLocalRing.closedPoint L : Spec (CommRingCat.of L))
  exact h.symm ▸ genericPoint_mem_nonempty X U

private noncomputable def extensionGenericCoordinates (U : X.Opens) [Nonempty U] :
    Γ(Spec (CommRingCat.of L), (extensionGenericMap X L) ⁻¹ᵁ U) ≅ CommRingCat.of L :=
  (Spec (CommRingCat.of L)).presheaf.mapIso
      (eqToIso (Scheme.preimage_eq_top_of_closedPoint_mem (extensionGenericMap X L)
        (extensionGenericMap_closedPoint_mem X L U)).symm).op ≪≫
    Scheme.ΓSpecIso (CommRingCat.of L)

set_option backward.isDefEq.respectTransparency false in
private theorem extensionGenericCoordinates_compat (U : X.Opens) [Nonempty U] :
    (extensionGenericMap X L).app U ≫ (extensionGenericCoordinates X L U).hom =
      X.germToFunctionField U ≫ CommRingCat.ofHom (algebraMap X.functionField L) := by
  let f := extensionGenericMap X L
  let k := CommRingCat.ofHom (algebraMap X.functionField L)
  have hz := extensionGenericMap_closedPoint_mem X L U
  calc
    _ = X.presheaf.germ U (f (IsLocalRing.closedPoint L)) hz ≫ Scheme.stalkClosedPointTo f :=
      (Scheme.germ_stalkClosedPointTo f U hz).symm
    _ = _ := Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk k U hz

set_option backward.isDefEq.respectTransparency false in
private noncomputable def extensionIntegralClosureEquiv (U : X.Opens) [Nonempty U] :
    letI := ((extensionGenericMap X L).app U).hom.toAlgebra
    letI := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
    integralClosure Γ(X, U) Γ(Spec (CommRingCat.of L), (extensionGenericMap X L) ⁻¹ᵁ U)
      ≃ₐ[Γ(X, U)] integralClosure Γ(X, U) L := by
  let A := Γ(X, U)
  let B := Γ(Spec (CommRingCat.of L), (extensionGenericMap X L) ⁻¹ᵁ U)
  let _ : Algebra A B := ((extensionGenericMap X L).app U).hom.toAlgebra
  let _ : Algebra A L := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
  let e := extensionGenericCoordinates X L U
  let E : B ≃ₐ[A] L :=
    { e.commRingCatIsoToRingEquiv with
      commutes' := fun a => congrArg (fun k : A ⟶ CommRingCat.of L => k a)
        (extensionGenericCoordinates_compat X L U) }
  exact E.mapIntegralClosure

set_option backward.isDefEq.respectTransparency false in
/-- A finite separable function-field extension has finite normalization on a nonempty
Noetherian normal affine open. -/
theorem fieldNormalizationMap_finite_app [FiniteDimensional X.functionField L]
    [Algebra.IsSeparable X.functionField L]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    [IsIntegrallyClosed Γ(X, U)] [IsNoetherianRing Γ(X, U)] :
    ((fieldNormalizationMap X L).app U).hom.Finite := by
  let f := extensionGenericMap X L
  let A := Γ(X, U)
  let B := Γ(Spec (CommRingCat.of L), f ⁻¹ᵁ U)
  let F := X.functionField
  let φ := X.germToFunctionField U
  let _ : Algebra A B := (f.app U).hom.toAlgebra
  let _ : Algebra A L := ((algebraMap F L).comp φ.hom).toAlgebra
  let _ : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsFractionRing A F := functionField_isFractionRing_of_isAffineOpen X U hU
  let _ : Module.Finite A (integralClosure A L) := IsIntegralClosure.finite A F L _
  let c := extensionIntegralClosureEquiv X L U
  let _ : Module.Finite A (integralClosure A B) :=
    Module.Finite.of_surjective c.symm.toLinearMap c.symm.surjective
  have hFinite : (algebraMap A (integralClosure A B)).Finite := RingHom.finite_algebraMap.mpr inferInstance
  change (f.fromNormalization.app U).hom.Finite
  rw [f.fromNormalization_app hU, CommRingCat.hom_comp]
  exact (RingHom.Finite.of_surjective _
    (f.normalizationObjIso hU).commRingCatIsoToRingEquiv.symm.surjective).comp hFinite

private theorem normalizationGeneric_preimage_top (U : X.Opens) [Nonempty U] :
    (⊤ : (Spec (CommRingCat.of L)).Opens) ≤
      (extensionToNormalization X L) ⁻¹ᵁ ((fieldNormalizationMap X L) ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, extensionToNormalization_comp]
  exact (Scheme.preimage_eq_top_of_closedPoint_mem (extensionGenericMap X L)
    (extensionGenericMap_closedPoint_mem X L U)).ge

/-- The map from affine normalization coordinates to the original extension
field, obtained by restricting functions along the generic-point morphism. -/
noncomputable def normalizationSectionsToField (U : X.Opens) [Nonempty U] :
    Γ(fieldNormalization X L, (fieldNormalizationMap X L) ⁻¹ᵁ U) ⟶ CommRingCat.of L :=
  (extensionToNormalization X L).appLE _ ⊤ (normalizationGeneric_preimage_top X L U) ≫
    (Scheme.ΓSpecIso (CommRingCat.of L)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem normalizationSectionsToField_factorization (U : X.Opens) (hU : IsAffineOpen U)
    [Nonempty U] :
    let f := extensionGenericMap X L
    letI := (f.app U).hom.toAlgebra
    normalizationSectionsToField X L U =
      (f.normalizationObjIso hU).hom ≫ CommRingCat.ofHom
        (integralClosure Γ(X, U) Γ(Spec (CommRingCat.of L), f ⁻¹ᵁ U)).val.toRingHom ≫
        (extensionGenericCoordinates X L U).hom := by
  let f := extensionGenericMap X L
  letI := (f.app U).hom.toAlgebra
  change normalizationSectionsToField X L U = (f.normalizationObjIso hU).hom ≫
    CommRingCat.ofHom (integralClosure Γ(X, U) Γ(Spec (CommRingCat.of L), f ⁻¹ᵁ U)).val.toRingHom ≫
      (extensionGenericCoordinates X L U).hom
  rw [← Category.assoc, f.normalizationObjIso_hom_val hU]
  simp only [normalizationSectionsToField, extensionGenericCoordinates, Scheme.Hom.appLE,
    Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, Category.assoc, ← Functor.map_comp_assoc]
  congr 2

set_option backward.isDefEq.respectTransparency false in
/-- The generic evaluation on normalization sections extends the
natural map on base sections to the extension field. -/
theorem normalizationSectionsToField_comp_app (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    (fieldNormalizationMap X L).app U ≫ normalizationSectionsToField X L U =
      X.germToFunctionField U ≫ CommRingCat.ofHom (algebraMap X.functionField L) := by
  let f := extensionGenericMap X L
  let A := Γ(X, U)
  let B := Γ(Spec (CommRingCat.of L), f ⁻¹ᵁ U)
  letI : Algebra A B := (f.app U).hom.toAlgebra
  let e := f.normalizationObjIso hU
  let v := CommRingCat.ofHom (integralClosure A B).val.toRingHom
  let d := extensionGenericCoordinates X L U
  have he : (fieldNormalizationMap X L).app U ≫ e.hom =
      CommRingCat.ofHom (algebraMap A (integralClosure A B)) := by
    change f.fromNormalization.app U ≫ e.hom = _
    rw [f.fromNormalization_app hU, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hv : CommRingCat.ofHom (algebraMap A (integralClosure A B)) ≫ v = f.app U := rfl
  rw [normalizationSectionsToField_factorization X L U hU]
  calc
    _ = ((fieldNormalizationMap X L).app U ≫ e.hom) ≫ v ≫ d.hom := by
      simp only [Category.assoc, e, v, d, A, B, f]
    _ = f.app U ≫ d.hom := by rw [he, ← Category.assoc, hv]
    _ = _ := extensionGenericCoordinates_compat X L U

set_option backward.isDefEq.respectTransparency false in
/-- Regular functions on a normalization affine open are integral over the
base section ring when evaluated in the extension field. -/
theorem normalizationSectionsToField_isIntegral (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (x : Γ(fieldNormalization X L, (fieldNormalizationMap X L) ⁻¹ᵁ U)) :
    letI := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
    IsIntegral Γ(X, U) (normalizationSectionsToField X L U x) := by
  let f := extensionGenericMap X L
  letI := (f.app U).hom.toAlgebra
  letI := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
  let y := (f.normalizationObjIso hU).hom x
  let z := extensionIntegralClosureEquiv X L U y
  have hz : normalizationSectionsToField X L U x = (z : L) :=
    ConcreteCategory.congr_hom (normalizationSectionsToField_factorization X L U hU) x
  rw [hz]
  exact z.property

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual map on affine normalization coordinates is the localization
map to their fraction field. -/
theorem normalizationSectionsToField_isFractionRing [FiniteDimensional X.functionField L]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI := (normalizationSectionsToField X L U).hom.toAlgebra
    IsFractionRing Γ(fieldNormalization X L, (fieldNormalizationMap X L) ⁻¹ᵁ U) L := by
  let f := extensionGenericMap X L
  let n := fieldNormalizationMap X L
  let V := n ⁻¹ᵁ U
  let W := f ⁻¹ᵁ U
  let F := X.functionField
  let A := Γ(X, U)
  let B := Γ(Spec (CommRingCat.of L), W)
  let _ : Algebra A B := (f.app U).hom.toAlgebra
  let _ : Algebra A L := ((algebraMap F L).comp (X.germToFunctionField U).hom).toAlgebra
  let _ : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsFractionRing A F := functionField_isFractionRing_of_isAffineOpen X U hU
  let C := integralClosure A L
  let d := extensionGenericCoordinates X L U
  let e : Γ(fieldNormalization X L, V) ≃+* C :=
    (f.normalizationObjIso hU).commRingCatIsoToRingEquiv.trans
      (extensionIntegralClosureEquiv X L U).toRingEquiv
  have hd : normalizationSectionsToField X L U =
      (f.normalizationObjIso hU).hom ≫
        CommRingCat.ofHom (integralClosure A B).val.toRingHom ≫ d.hom := by
    exact normalizationSectionsToField_factorization X L U hU
  let _ : Algebra Γ(fieldNormalization X L, V) L :=
    (normalizationSectionsToField X L U).hom.toAlgebra
  let _ : IsFractionRing C L := integralClosure.isFractionRing_of_finite_extension F L
  exact IsFractionRing.of_ringEquiv_left e (fun x =>
    congrArg (fun g : Γ(fieldNormalization X L, V) ⟶ CommRingCat.of L => g x) hd)

/-- The inverse image of a nonempty open under normalization is nonempty. -/
theorem fieldNormalization_preimage_nonempty (U : X.Opens) [Nonempty U] :
    Nonempty ((fieldNormalizationMap X L) ⁻¹ᵁ U) := by
  obtain ⟨u⟩ := (inferInstance : Nonempty U)
  obtain ⟨x, hx⟩ := fieldNormalizationMap_surjective X L u.val
  refine ⟨⟨x, ?_⟩⟩
  change fieldNormalizationMap X L x ∈ U
  exact hx.symm ▸ u.property

set_option backward.isDefEq.respectTransparency false in
/-- The function field of the relative normalization is the given
finite extension, via the actual evaluation of affine sections. -/
noncomputable def fieldNormalizationFunctionFieldEquiv [FiniteDimensional X.functionField L]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    (fieldNormalization X L).functionField ≃+* L := by
  let N := fieldNormalization X L
  let n := fieldNormalizationMap X L
  let V := n ⁻¹ᵁ U
  letI : Nonempty V := fieldNormalization_preimage_nonempty X L U
  letI : Algebra Γ(N, V) L := (normalizationSectionsToField X L U).hom.toAlgebra
  letI : IsFractionRing Γ(N, V) L := normalizationSectionsToField_isFractionRing X L U hU
  letI : IsFractionRing Γ(N, V) N.functionField :=
    functionField_isFractionRing_of_isAffineOpen N V (hU.preimage n)
  exact (IsLocalization.algEquiv (nonZeroDivisors Γ(N, V)) N.functionField L).toRingEquiv

set_option backward.isDefEq.respectTransparency false in
/-- The function-field identification takes the germ of a section
to the actual value of that section in the specified extension field. -/
theorem fieldNormalizationFunctionFieldEquiv_germ [FiniteDimensional X.functionField L]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    let N := fieldNormalization X L
    let V := (fieldNormalizationMap X L) ⁻¹ᵁ U
    letI : Nonempty V := fieldNormalization_preimage_nonempty X L U
    ∀ b : Γ(N, V), fieldNormalizationFunctionFieldEquiv X L U hU (N.germToFunctionField V b) =
      normalizationSectionsToField X L U b := by
  let N := fieldNormalization X L
  let n := fieldNormalizationMap X L
  let V := n ⁻¹ᵁ U
  letI : Nonempty V := fieldNormalization_preimage_nonempty X L U
  letI : Algebra Γ(N, V) L := (normalizationSectionsToField X L U).hom.toAlgebra
  letI : IsFractionRing Γ(N, V) L := normalizationSectionsToField_isFractionRing X L U hU
  letI : IsFractionRing Γ(N, V) N.functionField :=
    functionField_isFractionRing_of_isAffineOpen N V (hU.preimage n)
  change ∀ b : Γ(N, V), fieldNormalizationFunctionFieldEquiv X L U hU
    (N.germToFunctionField V b) = normalizationSectionsToField X L U b
  intro b
  exact (IsLocalization.algEquiv (nonZeroDivisors Γ(N, V)) N.functionField L).commutes b

set_option backward.isDefEq.respectTransparency false in
/-- The actual affine normalization ring is the integral closure of
the base affine ring under its generic evaluation map. -/
theorem normalizationSectionsToField_isIntegralClosure [FiniteDimensional X.functionField L]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
    letI := (normalizationSectionsToField X L U).hom.toAlgebra
    IsIntegralClosure Γ(fieldNormalization X L, (fieldNormalizationMap X L) ⁻¹ᵁ U) Γ(X, U) L := by
  let f := extensionGenericMap X L
  let V := (fieldNormalizationMap X L) ⁻¹ᵁ U
  let B := Γ(fieldNormalization X L, V)
  letI := (f.app U).hom.toAlgebra
  letI : Algebra Γ(X, U) L := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
  letI : Algebra B L := (normalizationSectionsToField X L U).hom.toAlgebra
  letI : IsFractionRing B L := normalizationSectionsToField_isFractionRing X L U hU
  let e : B ≃+* integralClosure Γ(X, U) L := (f.normalizationObjIso hU).commRingCatIsoToRingEquiv.trans
    (extensionIntegralClosureEquiv X L U).toRingEquiv
  have he (x : B) : algebraMap B L x = (e x : L) :=
    ConcreteCategory.congr_hom (normalizationSectionsToField_factorization X L U hU) x
  refine ⟨IsFractionRing.injective B L, fun {x} => ⟨?_, ?_⟩⟩
  · intro hx
    let y : integralClosure Γ(X, U) L := ⟨x, hx⟩
    exact ⟨e.symm y, (he _).trans (congrArg Subtype.val (e.apply_symm_apply y))⟩
  · rintro ⟨y, rfl⟩
    rw [he]
    exact (e y).property

set_option backward.isDefEq.respectTransparency false in
theorem extensionToNormalization_eq_specMap (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    extensionToNormalization X L = Spec.map (normalizationSectionsToField X L U) ≫
      (hU.preimage (fieldNormalizationMap X L)).fromSpec := by
  let f := extensionToNormalization X L
  let hV := hU.preimage (fieldNormalizationMap X L)
  let G := Spec (CommRingCat.of L)
  let e := Scheme.ΓSpecIso (CommRingCat.of L)
  have h := IsAffineOpen.SpecMap_appLE_fromSpec f hV (isAffineOpen_top G)
    (normalizationGeneric_preimage_top X L U)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h
  calc
    f = Spec.map e.hom ≫ (Spec.map e.inv ≫ f) := by
      rw [← Category.assoc, ← Spec.map_comp, e.inv_hom_id, Spec.map_id, Category.id_comp]
    _ = _ := by
      rw [← h, ← Category.assoc, ← Spec.map_comp]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- Any finite normal affine model in the extension field gives the normalization ring. -/
noncomputable def fieldNormalizationAffineAlgebraEquiv (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (C : Type u) [CommRing C] [IsDomain C] [Algebra Γ(X, U) C] [Algebra C L]
    [Module.Finite Γ(X, U) C] [IsIntegrallyClosed C] [IsFractionRing C L] :
    letI := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
    letI := ((fieldNormalizationMap X L).app U).hom.toAlgebra
    IsScalarTower Γ(X, U) C L →
      Γ(fieldNormalization X L, (fieldNormalizationMap X L) ⁻¹ᵁ U) ≃ₐ[Γ(X, U)] C := by
  let f := extensionGenericMap X L
  let n := fieldNormalizationMap X L
  let A := Γ(X, U)
  let B := Γ(Spec (CommRingCat.of L), f ⁻¹ᵁ U)
  let _ : Algebra A B := (f.app U).hom.toAlgebra
  let _ : Algebra A L := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
  let _ : Algebra A Γ(fieldNormalization X L, n ⁻¹ᵁ U) := (n.app U).hom.toAlgebra
  intro hTower
  let _ : IsScalarTower A C L := hTower
  let _ : Algebra.IsIntegral A C := inferInstance
  let _ : IsIntegrallyClosedIn C L := (isIntegrallyClosed_iff_isIntegrallyClosedIn L).mp inferInstance
  let _ : IsIntegralClosure C A L := IsIntegralClosure.of_isIntegrallyClosedIn
  let e := f.normalizationObjIso hU
  have he : n.app U ≫ e.hom = CommRingCat.ofHom (algebraMap A (integralClosure A B)) := by
    change f.fromNormalization.app U ≫ e.hom = _
    rw [f.fromNormalization_app hU, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let eA : Γ(fieldNormalization X L, n ⁻¹ᵁ U) ≃ₐ[A] integralClosure A B :=
    { e.commRingCatIsoToRingEquiv with
      commutes' := fun a => congrArg (fun k : A ⟶ CommRingCat.of (integralClosure A B) => k a) he }
  exact eA.trans ((extensionIntegralClosureEquiv X L U).trans
    (IsIntegralClosure.equiv A (integralClosure A L) L C))

set_option backward.isDefEq.respectTransparency false in
/-- The affine normalization equivalence preserves the specified embeddings
in the extension field. -/
theorem fieldNormalizationAffineAlgebraEquiv_toField (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (C : Type u) [CommRing C] [IsDomain C] [Algebra Γ(X, U) C] [Algebra C L]
    [Module.Finite Γ(X, U) C] [IsIntegrallyClosed C] [IsFractionRing C L] :
    letI := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
    ∀ (h : IsScalarTower Γ(X, U) C L)
      (x : Γ(fieldNormalization X L, (fieldNormalizationMap X L) ⁻¹ᵁ U)),
      algebraMap C L (fieldNormalizationAffineAlgebraEquiv X L U hU C h x) =
        normalizationSectionsToField X L U x := by
  let f := extensionGenericMap X L
  let A := Γ(X, U)
  let B := Γ(Spec (CommRingCat.of L), f ⁻¹ᵁ U)
  letI : Algebra A B := (f.app U).hom.toAlgebra
  letI : Algebra A L := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
  intro h x
  letI : IsScalarTower A C L := h
  letI : Algebra.IsIntegral A C := inferInstance
  letI : IsIntegrallyClosedIn C L := (isIntegrallyClosed_iff_isIntegrallyClosedIn L).mp inferInstance
  letI : IsIntegralClosure C A L := IsIntegralClosure.of_isIntegrallyClosedIn
  let y : integralClosure A B := (f.normalizationObjIso hU).hom x
  change algebraMap C L (IsIntegralClosure.equiv A (integralClosure A L) L C
    (extensionIntegralClosureEquiv X L U y)) = _
  rw [IsIntegralClosure.algebraMap_equiv]
  exact congrArg (fun k => k x) (normalizationSectionsToField_factorization X L U hU).symm

set_option backward.isDefEq.respectTransparency false in
/-- On such an affine open the geometric normalization is the spectrum of the model. -/
noncomputable def fieldNormalizationAffineChartIso (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (C : Type u) [CommRing C] [IsDomain C] [Algebra Γ(X, U) C] [Algebra C L]
    [Module.Finite Γ(X, U) C] [IsIntegrallyClosed C] [IsFractionRing C L] :
    letI := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
    IsScalarTower Γ(X, U) C L →
      (((fieldNormalizationMap X L) ⁻¹ᵁ U).toScheme ≅ Spec (CommRingCat.of C)) := fun h => by
  let n := fieldNormalizationMap X L
  let _ : Algebra Γ(X, U) Γ(fieldNormalization X L, n ⁻¹ᵁ U) := (n.app U).hom.toAlgebra
  let e : Γ(fieldNormalization X L, n ⁻¹ᵁ U) ≃ₐ[Γ(X, U)] C :=
    fieldNormalizationAffineAlgebraEquiv X L U hU C h
  exact (hU.preimage n).isoSpec ≪≫
    Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.symm.op

set_option backward.isDefEq.respectTransparency false in
/-- The affine normalization isomorphism identifies the restriction of the
normalization morphism with the structure map of the finite model. -/
theorem fieldNormalizationAffineChartIso_comp (U : X.Opens) (hU : IsAffineOpen U)
    [Nonempty U] (C : Type u) [CommRing C] [IsDomain C] [Algebra Γ(X, U) C] [Algebra C L]
    [Module.Finite Γ(X, U) C] [IsIntegrallyClosed C] [IsFractionRing C L] :
    letI := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
    ∀ h : IsScalarTower Γ(X, U) C L,
      (fieldNormalizationAffineChartIso X L U hU C h).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) C)) =
          (fieldNormalizationMap X L ∣_ U) ≫ hU.isoSpec.hom := by
  intro h
  let n := fieldNormalizationMap X L
  let V := n ⁻¹ᵁ U
  let _ : Algebra Γ(X, U) Γ(fieldNormalization X L, V) := (n.app U).hom.toAlgebra
  let e : Γ(fieldNormalization X L, V) ≃ₐ[Γ(X, U)] C :=
    fieldNormalizationAffineAlgebraEquiv X L U hU C h
  have he : CommRingCat.ofHom (algebraMap Γ(X, U) C) ≫
      CommRingCat.ofHom e.symm.toRingHom = n.app U :=
    CommRingCat.hom_ext (RingHom.ext e.symm.commutes)
  change ((hU.preimage n).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) C)) = _
  rw [Category.assoc, ← Spec.map_comp, he]
  exact Scheme.Opens.toSpecΓ_naturality n U

end Uniruledness.AbelianCover
