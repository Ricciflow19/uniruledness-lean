import Uniruledness.AppendixA.FrameSectionCoordinates
import Uniruledness.AppendixA.ModuleCoverSections
import Uniruledness.AppendixA.WallCurveComparison
import Uniruledness.AppendixA.WallLineBundleDegree

/-!
# Global sections and degrees on a geometric wall curve

A global section gives compatible polynomial coordinates on the two
affine charts. If the section is nonzero then its transition has
nonnegative Laurent order.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory LaurentPolynomial

universe u

variable (K : Type u) [Field K]

local instance (w : WallIndex) (e : Fin 2) : IsOpenImmersion (wallAffineChart K w e) :=
  wallAffineChart_isOpenImmersion K w e

local instance (w : WallIndex) : IsOpenImmersion (wallLaurentCurveMap K w) := by
  let _ : IsOpenImmersion (wallLaurentLeft K) := wallLaurentLeft_isOpenImmersion K
  unfold wallLaurentCurveMap
  infer_instance

local instance (e : Fin 2) : IsOpenImmersion (wallLaurentProjection K e) := by
  let _ : IsOpenImmersion (wallLaurentProjection K e ≫ wallAffineChart K 0 e) :=
    (wallLaurentProjection_comp_affineChart K 0 e).symm ▸ inferInstanceAs
      (IsOpenImmersion (wallLaurentCurveMap K 0))
  exact IsOpenImmersion.of_comp (wallLaurentProjection K e) (wallAffineChart K 0 e)

/-- The affine wall frame expressed using restriction along the chart. -/
noncomputable def wallAffineRestrictFrame {w : WallIndex} {M : (wallCurve K w).Modules}
    (E : WallAffineFrames K M) (e : Fin 2) :
    M.restrict (wallAffineChart K w e) ≅ structureModule (Spec (CommRingCat.of (Polynomial K))) :=
  (Scheme.Modules.restrictFunctorIsoPullback (wallAffineChart K w e)).app M ≪≫ E e

/-- The restriction frame on the Laurent overlap induced by either wall chart. -/
noncomputable def wallLaurentRestrictFrame {w : WallIndex} {M : (wallCurve K w).Modules}
    (E : WallAffineFrames K M) (e : Fin 2) :
    M.restrict (wallLaurentCurveMap K w) ≅ structureModule (Spec (CommRingCat.of (LaurentPolynomial K))) :=
  restrictionFactorization (wallLaurentProjection K e) (wallAffineChart K w e) (wallLaurentCurveMap K w)
    (wallLaurentProjection_comp_affineChart K w e) M ≪≫
      restrictFrame (wallLaurentProjection K e) (wallAffineRestrictFrame K E e)

/-- The coordinate of a global section in an affine wall frame. -/
noncomputable def wallAffineSectionCoordinate {w : WallIndex} {M : (wallCurve K w).Modules}
    (E : WallAffineFrames K M) (s : Γ(M, ⊤)) (e : Fin 2) : Polynomial K :=
  specSectionCoordinate (wallAffineRestrictFrame K E e) (restrictSection (wallAffineChart K w e) M s)

set_option backward.isDefEq.respectTransparency false in
theorem wallLaurentRestrictFrame_pullback {w : WallIndex} {M : (wallCurve K w).Modules}
    (E : WallAffineFrames K M) (e : Fin 2) :
    openFramePullback (wallLaurentCurveMap K w) (wallLaurentRestrictFrame K E e) =
      wallFrameOnLaurent K e (E e) := by
  let f := wallLaurentProjection K e
  let g := wallAffineChart K w e
  let k := wallLaurentCurveMap K w
  let h := wallLaurentProjection_comp_affineChart K w e
  let A := wallAffineRestrictFrame K E e
  have hA : openFramePullback g A = E e := by
    change ((Scheme.Modules.restrictFunctorIsoPullback g).app M).symm ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback g).app M ≪≫ E e) = E e
    exact Iso.symm_self_id_assoc _ _
  have hFrame := openFramePullback_onFactorization f g k h A
  rw [← Iso.trans_assoc ((Scheme.Modules.pullbackCongr h.symm).app M)
    ((Scheme.Modules.pullbackComp f g).symm.app M), hA] at hFrame
  exact hFrame

private theorem specSectionCoordinate_restrict_of_map {A B : CommRingCat.{u}} (r : A ⟶ B)
    (f : Spec B ⟶ Spec A) (hf : f = Spec.map r) [IsOpenImmersion f] {M : (Spec A).Modules}
    (E : M ≅ structureModule (Spec A)) (s : Γ(M, ⊤)) :
    specSectionCoordinate (restrictFrame f E) (restrictSection f M s) = r (specSectionCoordinate E s) := by
  subst f
  exact specSectionCoordinate_restrict r E s

set_option backward.isDefEq.respectTransparency false in
private theorem wallLaurentSectionCoordinate {w : WallIndex} {M : (wallCurve K w).Modules}
    (E : WallAffineFrames K M) (s : Γ(M, ⊤)) (e : Fin 2) :
    specSectionCoordinate (wallLaurentRestrictFrame K E e)
      (restrictSection (wallLaurentCurveMap K w) M s) =
        wallLaurentProjectionRingHom K e (wallAffineSectionCoordinate K E s e) := by
  let f := wallLaurentProjection K e
  let g := wallAffineChart K w e
  let k := wallLaurentCurveMap K w
  let h := wallLaurentProjection_comp_affineChart K w e
  let A := wallAffineRestrictFrame K E e
  change specSectionCoordinate (restrictFrame f A)
    ((restrictionFactorization f g k h M).hom.app ⊤ (restrictSection k M s)) = _
  rw [restrictSection_factorization]
  exact specSectionCoordinate_restrict_of_map (wallLaurentProjectionRingHom K e) f
    (wallLaurentProjection_eq_specMap K e) A (restrictSection g M s)

set_option backward.isDefEq.respectTransparency false in
/-- Polynomial coordinates of a global section satisfy the geometric Laurent transition. -/
theorem wallAffineSectionCoordinate_clutch {w : WallIndex} {M : (wallCurve K w).Modules}
    (E : WallAffineFrames K M) (s : Γ(M, ⊤)) :
    Polynomial.toLaurent (wallAffineSectionCoordinate K E s 0) =
      (specStructureModuleIsoUnit
        ((wallFrameOnLaurent K 1 (E 1)).symm ≪≫ wallFrameOnLaurent K 0 (E 0)) : LaurentPolynomial K) *
      invert (Polynomial.toLaurent (wallAffineSectionCoordinate K E s 1)) := by
  let F := wallLaurentRestrictFrame K E
  have hU : (wallFrameOnLaurent K 1 (E 1)).symm ≪≫ wallFrameOnLaurent K 0 (E 0) =
      (F 1).symm ≪≫ F 0 := by
    rw [← wallLaurentRestrictFrame_pullback K E 1, ← wallLaurentRestrictFrame_pullback K E 0]
    apply Iso.ext
    simp [openFramePullback, F]
  change wallLaurentProjectionRingHom K 0 (wallAffineSectionCoordinate K E s 0) =
    (specStructureModuleIsoUnit ((wallFrameOnLaurent K 1 (E 1)).symm ≪≫
      wallFrameOnLaurent K 0 (E 0)) : LaurentPolynomial K) *
        wallLaurentProjectionRingHom K 1 (wallAffineSectionCoordinate K E s 1)
  rw [← wallLaurentSectionCoordinate K E s 0, ← wallLaurentSectionCoordinate K E s 1, hU]
  exact specSectionCoordinate_changeFrame (F 1) (F 0) (restrictSection (wallLaurentCurveMap K w) M s)

set_option backward.isDefEq.respectTransparency false in
private theorem wallAffineSectionCoordinate_injective {w : WallIndex} {M : (wallCurve K w).Modules}
    (E : WallAffineFrames K M) :
    Function.Injective (fun s : Γ(M, ⊤) => wallAffineSectionCoordinate K E s) := by
  intro s t h
  let C := wallAffineCover K w
  let U (e : Fin 2) := (wallAffineChart K w e) ''ᵁ (⊤ : (C.X e).Opens)
  have hU : iSup U = ⊤ := by
    simp only [U, Scheme.Hom.image_top_eq_opensRange]
    exact C.iSup_opensRange
  apply (globalSectionsEquivCover M U hU).injective
  apply Subtype.ext
  funext e
  let F := wallAffineRestrictFrame K E e
  have h₁ := (ConcreteCategory.bijective_of_isIso (F.hom.app ⊤)).injective
  have h₂ := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).hom).injective
  change restrictSection (wallAffineChart K w e) M s = restrictSection (wallAffineChart K w e) M t
  exact h₁ (h₂ (congrFun h e))

/-- A wall line bundle with a nonzero global section has nonnegative degree. -/
theorem wallLineBundleDegree_nonneg_of_nonzero_section {w : WallIndex} {M : (wallCurve K w).Modules}
    (E : WallAffineFrames K M) (s : Γ(M, ⊤)) (hs : s ≠ 0) : 0 ≤ wallLineBundleDegree K E := by
  have h := wallAffineSectionCoordinate_clutch K E s
  have hq : wallAffineSectionCoordinate K E s 1 ≠ 0 := by
    intro hq
    have hp : wallAffineSectionCoordinate K E s 0 = 0 := by
      apply Polynomial.toLaurent_injective
      simpa only [hq, map_zero, mul_zero] using h
    apply hs
    apply wallAffineSectionCoordinate_injective K E
    funext e
    have hz : wallAffineSectionCoordinate K E 0 e = 0 := by
      simp only [wallAffineSectionCoordinate, restrictSection, map_zero]
      exact specSectionCoordinate_zero _
    change wallAffineSectionCoordinate K E s e = wallAffineSectionCoordinate K E 0 e
    rw [hz]
    fin_cases e
    · exact hp
    · exact hq
  exact orderAtChartOrigin_nonneg_of_polynomial_clutch K _ hq h

end Uniruledness.AppendixA
