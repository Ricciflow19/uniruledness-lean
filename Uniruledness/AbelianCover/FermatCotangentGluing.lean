import Uniruledness.AbelianCover.FermatGenericDifferential
import Uniruledness.AbelianCover.SchemeAffineChartSectionAlgebra
import Uniruledness.AbelianCover.SchemeCotangentAffineSectionComparison
import Uniruledness.AbelianCover.SchemeCotangentAffineCover
import Uniruledness.AbelianCover.SmoothCotangentFractionField
import Uniruledness.AppendixA.ModuleCoverSections
import Uniruledness.AppendixA.ModuleGlobalFrames

/-!
# The global regular differential on the smooth projective Fermat cubic
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite Uniruledness.AppendixA
open TopologicalSpace

noncomputable section

variable (K : Type) [Field K] [CharZero K]

private abbrev X := fermatPlaneCurve K
private abbrev p := fermatPlaneCurveMap K
private abbrev A (i : Fin 3) := hypersurfaceAffineRing (F := fermatPlaneEquation K) i
private abbrev chart (i : Fin 3) := projectiveHypersurfaceChart (fermatPlaneEquation_homogeneous K) i

local instance fermatGluingIntegral : IsIntegral (X K) := fermatPlaneCurve_isIntegral K
local instance fermatGround : Algebra K (X K).functionField := fermatFunctionFieldAlgebra K
local instance fermatGluingChartNonempty (i : Fin 3) : Nonempty (Spec (CommRingCat.of (A K i))) :=
  fermatPlaneChart_nonempty K i

private abbrev U (i : Fin 3) : (X K).Opens := chart K i ''ᵁ ⊤
private abbrev Q := schemeRelativeCotangentSheaf K (p K)
private abbrev R := schemeSectionsOver K (p K)
private abbrev P := schemeCotangentPresheaf K (p K)
private abbrev η := schemeRelativeCotangentToSheafSections K (p K)

private theorem U_range (i : Fin 3) : U K i = (chart K i).opensRange :=
  (chart K i).image_top_eq_opensRange

private theorem U_affine (i : Fin 3) : IsAffineOpen (U K i) := by
  rw [U_range]
  exact isAffineOpen_opensRange _

local instance U_nonempty (i : Fin 3) : Nonempty (U K i) := by
  obtain ⟨x⟩ := fermatPlaneChart_nonempty K i
  exact ⟨⟨chart K i x, ⟨x, trivial, rfl⟩⟩⟩

private theorem generic_mem (V : (X K).Opens) [Nonempty V] : genericPoint (X K) ∈ V :=
  ((genericPoint_spec (X K)).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)

private theorem U_covers : iSup (U K) = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨i, x, hx⟩ := (projectiveHypersurfaceOpenCover (fermatPlaneEquation_homogeneous K)).exists_eq y
  exact Opens.mem_iSup.mpr ⟨i, x, trivial, hx⟩

private theorem U_inf_affine (i j : Fin 3) : IsAffineOpen (U K i ⊓ U K j) := by
  rw [U_range K i, U_range K j, ← Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion, projectiveHypersurfaceChart_preimage]
  exact IsAffineOpen.Spec_basicOpen _

private def coordinates (i : Fin 3) : A K i ≃ₐ[K] (R K).obj (op (U K i)) :=
  schemeAffineChartSectionAlgEquiv K (p K) _ (chart K i) (projectiveHypersurfaceChart_comp_structureMap _ i)

set_option backward.isDefEq.respectTransparency false in
private theorem ground_germ_top (V : (X K).Opens) [Nonempty V] :
    schemeSectionsGroundHom K (p K) V ≫ (X K).germToFunctionField V =
      schemeSectionsGroundHom K (p K) ⊤ ≫ (X K).germToFunctionField ⊤ := by
  let t : V ⟶ (⊤ : (X K).Opens) := homOfLE le_top
  rw [← schemeSectionsGroundHom_naturality K (p K) t.op, Category.assoc,
    (X K).presheaf.germ_res] <;> rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem ground_germ_chart_zero (V : (X K).Opens) [Nonempty V] :
    schemeSectionsGroundHom K (p K) V ≫ (X K).germToFunctionField V =
      CommRingCat.ofHom (algebraMap K (A K 0)) ≫ affineChartFunctionFieldMap (chart K 0) := by
  rw [ground_germ_top K V, ← ground_germ_top K (U K 0),
    schemeSectionsGroundHom_chart K (p K) _ (chart K 0) (projectiveHypersurfaceChart_comp_structureMap _ 0),
    Category.assoc]
  rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16500000 in
set_option backward.isDefEq.respectTransparency false in
private def germ (V : (X K).Opens) [Nonempty V] : (R K).obj (op V) →ₐ[K] (X K).functionField :=
  { toRingHom := ((X K).germToFunctionField V).hom
    commutes' := fun a => by
      change (schemeSectionsGroundHom K (p K) V ≫ (X K).germToFunctionField V) a =
        algebraMap K (X K).functionField a
      rw [ground_germ_chart_zero K V]
      rfl }

set_option maxHeartbeats 5900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem germ_cotangent_injective (V : (X K).Opens) [Nonempty V] (hV : IsAffineOpen V) :
    Function.Injective (cotangentOfAlgHom (germ K V)) := by
  let B := (R K).obj (op V)
  let F := (X K).functionField
  letI : IsDomain B := Function.Injective.isDomain (germ K V).toRingHom
    ((X K).germToFunctionField_injective V)
  letI : Algebra B F := (germ K V).toRingHom.toAlgebra
  letI : IsScalarTower K B F := IsScalarTower.of_algebraMap_eq (fun a => ((germ K V).commutes a).symm)
  letI : IsFractionRing B F := functionField_isFractionRing_of_isAffineOpen (X K) V hV
  letI : SmoothOfRelativeDimension 1 (p K) := fermatPlaneCurveMap_smoothOfRelativeDimension K
  letI : Smooth (p K) := SmoothOfRelativeDimension.smooth 1 (p K)
  letI : Algebra.Smooth K B := smoothSchemeAffineGroundSections K (p K) V hV
  intro x y h
  have he (z : Ω[B⁄K]) : cotangentOfAlgHom (germ K V) z = KaehlerDifferential.map K K B F z :=
    cotangentOfAlgebraMap_apply z
  rw [he, he] at h
  exact smoothCotangentFractionField_injective K B F h

set_option backward.isDefEq.respectTransparency false in
private theorem germ_restrict {V W : (X K).Opens} [Nonempty V] [Nonempty W] (h : W ≤ V) :
    (germ K W).comp ((R K).map (homOfLE h).op).hom = germ K V := by
  apply AlgHom.ext
  intro a
  have e : (X K).presheaf.map (homOfLE h).op ≫ (X K).germToFunctionField W =
      (X K).germToFunctionField V := (X K).presheaf.germ_res _ _ _
  exact ConcreteCategory.congr_hom e a

private def affineDifferential (i : Fin 3) : (P K).obj (op (U K i)) :=
  cotangentOfAlgHom (coordinates K i).toAlgHom (fermatProjectiveChartDifferential K i)

set_option backward.isDefEq.respectTransparency false in
private theorem affineDifferential_to_generic (i : Fin 3) :
    cotangentOfAlgHom (germ K (U K i)) (affineDifferential K i) =
      cotangentOfAlgHom (fermatGenericChartEvaluation K i) (fermatProjectiveChartDifferential K i) := by
  have e : (germ K (U K i)).comp (coordinates K i).toAlgHom = fermatGenericChartEvaluation K i := by
    apply AlgHom.ext
    intro a
    rfl
  change ((cotangentOfAlgHom (germ K (U K i))).comp
    (cotangentOfAlgHom (coordinates K i).toAlgHom)) _ = _
  rw [← cotangentOfAlgHom_comp, e]

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem affineDifferential_overlap (i j : Fin 3) :
    (P K).map (homOfLE (inf_le_left : U K i ⊓ U K j ≤ U K i)).op (affineDifferential K i) =
      (P K).map (homOfLE (inf_le_right : U K i ⊓ U K j ≤ U K j)).op (affineDifferential K j) := by
  let V := U K i ⊓ U K j
  letI : Nonempty V := ⟨⟨genericPoint (X K), generic_mem K (U K i), generic_mem K (U K j)⟩⟩
  let li := (homOfLE (inf_le_left : V ≤ U K i)).op
  let lj := (homOfLE (inf_le_right : V ≤ U K j)).op
  apply germ_cotangent_injective K V (U_inf_affine K i j)
  change ((cotangentOfAlgHom (germ K V)).comp (cotangentOfAlgHom ((R K).map li).hom))
      (affineDifferential K i) =
    ((cotangentOfAlgHom (germ K V)).comp (cotangentOfAlgHom ((R K).map lj).hom))
      (affineDifferential K j)
  rw [← cotangentOfAlgHom_comp, ← cotangentOfAlgHom_comp,
    germ_restrict K inf_le_left, germ_restrict K inf_le_right,
    affineDifferential_to_generic, affineDifferential_to_generic]
  exact fermatProjectiveChartDifferential_sameGeneric K i j

private def localSection (i : Fin 3) : Γ(Q K, U K i) :=
  (η K).app (op (U K i)) (affineDifferential K i)

set_option maxHeartbeats 5700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem localSection_compatible :
    TopCat.Presheaf.IsCompatible (Q K).presheaf (U K) (localSection K) := by
  intro i j
  let V := U K i ⊓ U K j
  let li := (homOfLE (inf_le_left : V ≤ U K i)).op
  let lj := (homOfLE (inf_le_right : V ≤ U K j)).op
  change (schemeModuleGroundPresheaf K (p K) (Q K)).map li
      ((η K).app (op (U K i)) (affineDifferential K i)) =
    (schemeModuleGroundPresheaf K (p K) (Q K)).map lj
      ((η K).app (op (U K j)) (affineDifferential K j))
  exact (ConcreteCategory.congr_hom ((η K).naturality li) (affineDifferential K i)).symm.trans
    ((congrArg ((η K).app (op V)) (affineDifferential_overlap K i j)).trans
      (ConcreteCategory.congr_hom ((η K).naturality lj) (affineDifferential K j)))

/-- The global regular differential obtained by gluing the cyclic affine generators. -/
def fermatGlobalDifferential : Γ(Q K, ⊤) :=
  (globalSectionsEquivCover (Q K) (U K) (U_covers K)).symm ⟨localSection K, localSection_compatible K⟩

/-- The global regular form restricts to the explicit local differential on each chart. -/
theorem fermatGlobalDifferential_restrict (i : Fin 3) :
    restrictGlobalSection (Q K) (U K) (fermatGlobalDifferential K) i = localSection K i := by
  let E := globalSectionsEquivCover (Q K) (U K) (U_covers K)
  exact congrArg (fun s => s.val i) (E.apply_symm_apply ⟨localSection K, localSection_compatible K⟩)

set_option maxHeartbeats 9100000 in
set_option backward.isDefEq.respectTransparency false in
private theorem localSection_generates (i : Fin 3) :
    letI : Module Γ(X K, U K i) Γ(Q K, U K i) := ((Q K).val.obj (op (U K i))).isModule
    Function.Bijective (fun a : Γ(X K, U K i) => a • localSection K i) := by
  let V := U K i
  let B := (R K).obj (op V)
  let N := Γ(Q K, V)
  letI : Module B N := ((Q K).val.obj (op V)).isModule
  let E := cotangentOfAlgEquiv (coordinates K i)
  let d := fermatProjectiveChartDifferential K i
  let g := (η K).app (op V)
  have hBij : Function.Bijective g :=
    schemeRelativeCotangentToSheafSections_affine_bijective K (p K) (U_affine K i)
  have hg (a : B) : g (E ((coordinates K i).symm a • d)) = a • localSection K i := by
    rw [cotangentOfAlgEquiv_smul, AlgEquiv.apply_symm_apply]
    exact schemeCotangentDerivationSectionMap_smul K (p K) _
      (schemeCotangentSheafUniversalDerivation K (p K)) (op V) a (E d)
  change Function.Bijective (fun a : B => a • localSection K i)
  rw [← funext hg]
  exact hBij.comp (E.bijective.comp
    ((fermatProjectiveChartDifferential_generates K i).comp (coordinates K i).symm.bijective))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The global regular differential trivializes the actual cotangent sheaf. -/
theorem fermatGlobalDifferential_isIso :
    IsIso (globalSectionHom (Q K) (fermatGlobalDifferential K)) := by
  let C := projectiveHypersurfaceOpenCover (fermatPlaneEquation_homogeneous K)
  let φ := globalSectionHom (Q K) (fermatGlobalDifferential K)
  apply schemeModule_isIso_of_openCover C φ
  intro i
  change Fin 3 at i
  let j := chart K i
  let B := CommRingCat.of (A K i)
  let V := U K i
  let F := Scheme.Modules.restrictFunctor j
  let M := F.obj (structureModule (X K))
  let N := F.obj (Q K)
  let ψ : M ⟶ N := F.map φ
  have hOne : φ.app V (1 : Γ(X K, V)) = localSection K i :=
    (globalSectionHom_app_one (Q K) (fermatGlobalDifferential K) V).trans
      (fermatGlobalDifferential_restrict K i)
  have hVal (a : Γ(X K, V)) : φ.app V a =
      letI : Module Γ(X K, V) Γ(Q K, V) := ((Q K).val.obj (op V)).isModule
      a • localSection K i := by
    letI : Module Γ(X K, V) Γ(Q K, V) := ((Q K).val.obj (op V)).isModule
    have h := Scheme.Modules.Hom.app_smul φ a (1 : Γ(X K, V))
    change φ.app V (a * (1 : Γ(X K, V))) = a • φ.app V (1 : Γ(X K, V)) at h
    simpa only [mul_one, hOne] using h
  have hBij : Function.Bijective (φ.app V) := by
    change Function.Bijective (fun a : Γ(X K, V) => φ.app V a)
    rw [funext hVal]
    exact localSection_generates K i
  let G := moduleSpecΓFunctor (R := B)
  let T := tilde.functor B
  let ε := (tilde.adjunction (R := B)).counit
  haveI : IsIso (G.map ψ) := (ConcreteCategory.isIso_iff_bijective _).mpr hBij
  haveI : IsIso M.fromTildeΓ := isIso_fromTildeΓ_iff.mpr
    ⟨ModuleCat.of B B, ⟨tildeSelf ≪≫ (Scheme.Modules.restrictUnitIso j).symm⟩⟩
  haveI : N.IsQuasicoherent := schemeRelativeCotangentAffineChart_isQuasicoherent K (p K) B j
  haveI : IsIso (ε.app M) := inferInstanceAs (IsIso M.fromTildeΓ)
  haveI : IsIso (ε.app N) := inferInstanceAs (IsIso N.fromTildeΓ)
  have h : T.map (G.map ψ) ≫ ε.app N = ε.app M ≫ ψ := ε.naturality ψ
  haveI : IsIso (ε.app M ≫ ψ) :=
    h ▸ inferInstanceAs (IsIso (T.map (G.map ψ) ≫ ε.app N))
  exact IsIso.of_isIso_comp_left (ε.app M) ψ

end

end Uniruledness.AbelianCover
