import Uniruledness.AbelianCover.HermitianLogPotentialDolbeault
import Uniruledness.AbelianCover.HolomorphicCotangentPresheaf
import Uniruledness.AbelianCover.HolomorphicFunctionSheaf
import Uniruledness.AbelianCover.NormalizationAffineCotangentEvaluation
import Uniruledness.AbelianCover.SchemeCotangentAffineOpenGround
import Uniruledness.AbelianCover.ToricCartierChernCocycles

/-!
# Regular function differentials in the analytic cotangent sheaf
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Opposite Set TopologicalSpace Uniruledness.AppendixA
open scoped Topology

noncomputable section

local instance regularDifferentialBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance regularDifferentialBaseCharZero : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev X := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ

local instance regularDifferentialCharted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
private abbrev c (i : Z) := chartAt V i

/-- The ordinary complex points lying in an algebraic open. -/
def normalizationComplexOpen (U : X.Opens) : Opens Z :=
  ⟨normalizationComplexPointSupport ⁻¹' (U : Set X), normalizationComplexPointSupport_isOpen_preimage U⟩

theorem normalizationComplexOpen_mono : Monotone normalizationComplexOpen :=
  fun _ _ h _ hx => h hx

variable {U W : X.Opens}

private abbrev chartFunction (hU : IsAffineOpen U) (r : Γ(X, U)) (i : Z) :=
  normalizationAffineSectionValue hU r ∘ (c i).symm

private theorem chartFunction_analyticAt (hU : IsAffineOpen U) (r : Γ(X, U)) (i : Z) (x : V)
    (hx : x ∈ cotangentChartDomain c (normalizationComplexOpen U) i) :
    AnalyticAt ℂ (chartFunction hU r i) x :=
  normalizationAffineSectionValue_analyticAt hU r (normalizationComplexPoint_has_analyticChart i).choose
    x hx.1 hx.2

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary differential of a regular affine section gives a section
of the holomorphic cotangent sheaf over the corresponding complex open. -/
def normalizationAffineSectionDifferential (hU : IsAffineOpen U) (r : Γ(X, U)) :
    holomorphicCotangentSections c (normalizationComplexOpen U) :=
  holomorphicCotangentSectionOfCoefficients c (normalizationComplexOpen U)
    (fun i => fderiv ℂ (chartFunction hU r i)) (by
      intro i x hx
      exact (chartFunction_analyticAt hU r i x hx).fderiv.differentiableAt.differentiableWithinAt) (by
      intro i j x hx hj
      let t := (c i).symm.trans (c j)
      have hT : AnalyticAt ℂ t x :=
        (normalizationComplexPoint_has_analyticChart i).choose.transition_analyticAt
          (normalizationComplexPoint_has_analyticChart j).choose x hx.1 hj
      have hInv : (c j).symm (t x) = (c i).symm x := (c j).left_inv hj
      have hy : t x ∈ cotangentChartDomain c (normalizationComplexOpen U) j := by
        refine ⟨(c j).map_source hj, ?_⟩
        change (c j).symm (t x) ∈ normalizationComplexOpen U
        rw [hInv]
        exact hx.2
      have hJ := chartFunction_analyticAt hU r j (t x) hy
      have hEq : (chartFunction hU r i) =ᶠ[𝓝 x] (chartFunction hU r j) ∘ t := by
        filter_upwards [t.open_source.eventually_mem ⟨hx.1, hj⟩] with y hy
        exact congrArg (normalizationAffineSectionValue hU r) ((c j).left_inv hy.2).symm
      rw [hEq.fderiv_eq (𝕜 := ℂ), fderiv_comp x hJ.differentiableAt hT.differentiableAt]
      rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Affine regular-function differentials commute with restriction
of the algebraic open and with analytic restriction. -/
theorem normalizationAffineSectionDifferential_restrict (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (h : W ≤ U) (r : Γ(X, U)) :
    holomorphicCotangentRestrict c (normalizationComplexOpen_mono h)
      (normalizationAffineSectionDifferential hU r) =
    normalizationAffineSectionDifferential hW ((X.presheaf.map (homOfLE h).op) r) := by
  apply Subtype.ext
  funext i x
  let a := c i
  have hW' : (a.symm x.val) ∈ normalizationComplexOpen W := x.property.2
  have hNear : ∀ᶠ y in 𝓝 x.val, normalizationComplexPointSupport (a.symm y) ∈ W :=
    (a.symm.continuousAt x.property.1).eventually
      ((normalizationComplexPointSupport_isOpen_preimage W).eventually_mem hW')
  have hEq : chartFunction hU r i =ᶠ[𝓝 x.val]
      chartFunction hW ((X.presheaf.map (homOfLE h).op) r) i := by
    filter_upwards [hNear] with y hy
    change normalizationAffineSectionValue hU r (a.symm y) =
      normalizationAffineSectionValue hW ((X.presheaf.map (homOfLE h).op) r) (a.symm y)
    rw [normalizationAffineSectionValue, normalizationAffineSectionValue, dite_eq_left (h hy), dite_eq_left hy]
    exact (normalizationAffineOpenEvaluation_restrict hU hW h (a.symm y) hy r).symm
  exact hEq.fderiv_eq (𝕜 := ℂ)


private abbrev ground := toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricStructureMap ℂ

private theorem affineEvaluation_ground_apply (hU : IsAffineOpen U) (q : Z)
    (hq : normalizationComplexPointSupport q ∈ U) (a : ℂ) :
    normalizationAffineOpenEvaluation hU q hq (schemeSectionsGroundHom ℂ ground U a) = a :=
  ConcreteCategory.congr_hom (normalizationAffineOpenEvaluation_ground hU q hq) a

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of regular sections is an algebra homomorphism into
the holomorphic functions on the corresponding complex open. -/
def normalizationAffineFunctionSection (hU : IsAffineOpen U) :
    letI : Algebra ℂ Γ(X, U) := (schemeSectionsGroundHom ℂ ground U).hom.toAlgebra
    Γ(X, U) →ₐ[ℂ] holomorphicFunctions c (normalizationComplexOpen U) := by
  letI : Algebra ℂ Γ(X, U) := (schemeSectionsGroundHom ℂ ground U).hom.toAlgebra
  let e (r : Γ(X, U)) (q : normalizationComplexOpen U) :=
    normalizationAffineOpenEvaluation hU q.val q.property r
  have he (r : Γ(X, U)) : e r ∈ holomorphicFunctions c (normalizationComplexOpen U) := by
    intro i x hx
    have hAt := (chartFunction_analyticAt hU r i x hx).differentiableAt
    apply DifferentiableAt.differentiableWithinAt
    apply hAt.congr_of_eventuallyEq
    filter_upwards [(cotangentChartDomain_open c (normalizationComplexOpen U) i).eventually_mem hx] with y hy
    rw [holomorphicFunctionInChart_apply c (e r) i y hy]
    change normalizationAffineOpenEvaluation hU ((c i).symm y) hy.2 r =
      normalizationAffineSectionValue hU r ((c i).symm y)
    have hyU : normalizationComplexPointSupport ((c i).symm y) ∈ U := hy.2
    rw [normalizationAffineSectionValue, dite_eq_left hyU]
  refine
    { toFun := fun r => ⟨e r, he r⟩
      map_one' := ?_
      map_mul' := ?_
      map_zero' := ?_
      map_add' := ?_
      commutes' := ?_ }
  · apply Subtype.ext
    funext q
    exact map_one (normalizationAffineOpenEvaluation hU q.val q.property)
  · intro r s
    apply Subtype.ext
    funext q
    exact map_mul (normalizationAffineOpenEvaluation hU q.val q.property) r s
  · apply Subtype.ext
    funext q
    exact map_zero (normalizationAffineOpenEvaluation hU q.val q.property)
  · intro r s
    apply Subtype.ext
    funext q
    exact map_add (normalizationAffineOpenEvaluation hU q.val q.property) r s
  · intro a
    apply Subtype.ext
    funext q
    exact affineEvaluation_ground_apply hU q.val q.property a

set_option backward.isDefEq.respectTransparency false in
/-- Chart coordinates of a regular function are analytic on the actual
complex open on which it is defined. -/
theorem normalizationAffineFunctionSection_inChart_analyticAt (hU : IsAffineOpen U) (r : Γ(X, U))
    (i : Z) (x : V) (hx : x ∈ cotangentChartDomain c (normalizationComplexOpen U) i) :
    AnalyticAt ℂ (holomorphicFunctionInChart c (normalizationComplexOpen U)
      (normalizationAffineFunctionSection hU r).val i) x := by
  apply (chartFunction_analyticAt hU r i x hx).congr
  filter_upwards [(cotangentChartDomain_open c (normalizationComplexOpen U) i).eventually_mem hx] with y hy
  rw [holomorphicFunctionInChart_apply c _ i y hy]
  change normalizationAffineSectionValue hU r ((c i).symm y) =
    normalizationAffineOpenEvaluation hU ((c i).symm y) hy.2 r
  have hyU : normalizationComplexPointSupport ((c i).symm y) ∈ U := hy.2
  rw [normalizationAffineSectionValue, dite_eq_left hyU]

private theorem chartFunction_eventually_eval (i : Z) (x : V)
    (hx : x ∈ cotangentChartDomain c (normalizationComplexOpen U) i) :
    ∀ᶠ y in 𝓝 x, normalizationComplexPointSupport ((c i).symm y) ∈ U :=
  ((c i).symm.continuousAt hx.1).eventually
    ((normalizationComplexPointSupport_isOpen_preimage U).eventually_mem hx.2)

private theorem chartFunction_eq_eval (hU : IsAffineOpen U) (r : Γ(X, U)) (i : Z) (x : V)
    (hx : normalizationComplexPointSupport ((c i).symm x) ∈ U) :
    chartFunction hU r i x = normalizationAffineOpenEvaluation hU ((c i).symm x) hx r :=
  dite_eq_left hx

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Differentiation of affine regular sections is a derivation in the
ordinary complex chart at each point of the open. -/
def normalizationAffineChartDerivation (hU : IsAffineOpen U) (i : Z) (x : V)
    (hx : x ∈ cotangentChartDomain c (normalizationComplexOpen U) i) :
    letI : Algebra ℂ Γ(X, U) := (schemeSectionsGroundHom ℂ ground U).hom.toAlgebra
    letI : Module Γ(X, U) (V →L[ℂ] ℂ) :=
      Module.compHom _ (normalizationAffineOpenEvaluation hU ((c i).symm x) hx.2)
    Derivation ℂ Γ(X, U) (V →L[ℂ] ℂ) := by
  letI : Algebra ℂ Γ(X, U) := (schemeSectionsGroundHom ℂ ground U).hom.toAlgebra
  let e := normalizationAffineOpenEvaluation hU ((c i).symm x) hx.2
  letI : Module Γ(X, U) (V →L[ℂ] ℂ) := Module.compHom _ e
  let D (r : Γ(X, U)) := fderiv ℂ (chartFunction hU r i) x
  have hNear := chartFunction_eventually_eval i x hx
  have hHol (r : Γ(X, U)) := (chartFunction_analyticAt hU r i x hx).differentiableAt
  let d : Γ(X, U) →ₗ[ℂ] (V →L[ℂ] ℂ) :=
    { toFun := D
      map_add' := fun r s => by
        have hEq : chartFunction hU (r + s) i =ᶠ[𝓝 x]
            chartFunction hU r i + chartFunction hU s i := by
          filter_upwards [hNear] with y hy
          change chartFunction hU (r + s) i y = chartFunction hU r i y + chartFunction hU s i y
          rw [chartFunction_eq_eval hU (r + s) i y hy, chartFunction_eq_eval hU r i y hy,
            chartFunction_eq_eval hU s i y hy, map_add]
        exact (hEq.fderiv_eq (𝕜 := ℂ)).trans (fderiv_add (hHol r) (hHol s))
      map_smul' := fun a r => by
        have hEq : chartFunction hU (a • r) i =ᶠ[𝓝 x] a • chartFunction hU r i := by
          filter_upwards [hNear] with y hy
          change chartFunction hU ((schemeSectionsGroundHom ℂ ground U a) * r) i y =
            a * chartFunction hU r i y
          rw [chartFunction_eq_eval hU _ i y hy, chartFunction_eq_eval hU r i y hy,
            map_mul, affineEvaluation_ground_apply]
        exact (hEq.fderiv_eq (𝕜 := ℂ)).trans ((hHol r).hasFDerivAt.const_smul a).fderiv }
  refine Derivation.mk' d (fun r s => ?_)
  have hEq : chartFunction hU (r * s) i =ᶠ[𝓝 x]
      chartFunction hU r i * chartFunction hU s i := by
    filter_upwards [hNear] with y hy
    change chartFunction hU (r * s) i y = chartFunction hU r i y * chartFunction hU s i y
    rw [chartFunction_eq_eval hU (r * s) i y hy, chartFunction_eq_eval hU r i y hy,
      chartFunction_eq_eval hU s i y hy, map_mul]
  change fderiv ℂ (chartFunction hU (r * s) i) x = e r • D s + e s • D r
  rw [hEq.fderiv_eq (𝕜 := ℂ), fderiv_mul (hHol r) (hHol s),
    chartFunction_eq_eval hU r i x hx.2, chartFunction_eq_eval hU s i x hx.2]

/-- The Kähler differential of an affine ring maps to the ordinary
holomorphic cotangent fiber via the derivation in a chart. -/
def normalizationAffineCotangentFiberMap (hU : IsAffineOpen U) (i : Z) (x : V)
    (hx : x ∈ cotangentChartDomain c (normalizationComplexOpen U) i) :
    letI : Algebra ℂ Γ(X, U) := (schemeSectionsGroundHom ℂ ground U).hom.toAlgebra
    letI : Module Γ(X, U) (V →L[ℂ] ℂ) :=
      Module.compHom _ (normalizationAffineOpenEvaluation hU ((c i).symm x) hx.2)
    Ω[Γ(X, U)⁄ℂ] →ₗ[Γ(X, U)] (V →L[ℂ] ℂ) := by
  letI : Algebra ℂ Γ(X, U) := (schemeSectionsGroundHom ℂ ground U).hom.toAlgebra
  letI : Module Γ(X, U) (V →L[ℂ] ℂ) :=
    Module.compHom _ (normalizationAffineOpenEvaluation hU ((c i).symm x) hx.2)
  letI : IsScalarTower ℂ Γ(X, U) (V →L[ℂ] ℂ) := IsScalarTower.of_algebraMap_smul fun a v => by
    change normalizationAffineOpenEvaluation hU ((c i).symm x) hx.2
      (schemeSectionsGroundHom ℂ ground U a) • v = a • v
    exact congrArg (fun t : ℂ => t • v)
      (affineEvaluation_ground_apply hU ((c i).symm x) hx.2 a)
  exact (normalizationAffineChartDerivation hU i x hx).liftKaehlerDifferential


private theorem chartFunction_compatible (hU : IsAffineOpen U) (r : Γ(X, U))
    (i j : Z) (x : V) (_hx : x ∈ cotangentChartDomain c (normalizationComplexOpen U) i)
    (hj : (c i).symm x ∈ (c j).source) :
    chartFunction hU r i x = chartFunction hU r j (c j ((c i).symm x)) :=
  congrArg (normalizationAffineSectionValue hU r) ((c j).left_inv hj).symm

private def mulRegularSection (hU : IsAffineOpen U) (r : Γ(X, U))
    (ω : holomorphicCotangentSections c (normalizationComplexOpen U)) :
    holomorphicCotangentSections c (normalizationComplexOpen U) :=
  holomorphicCotangentSection_smul c (normalizationComplexOpen U) (chartFunction hU r)
    (fun i x hx => (chartFunction_analyticAt hU r i x hx).differentiableAt.differentiableWithinAt)
    (chartFunction_compatible hU r) ω

set_option maxHeartbeats 5400000 in
set_option backward.isDefEq.respectTransparency false in
/-- An algebraic differential on an affine open gives compatible
holomorphic cotangent coefficients on the corresponding complex open. -/
def normalizationAffineCotangentSection (hU : IsAffineOpen U) :
    letI : Algebra ℂ Γ(X, U) := (schemeSectionsGroundHom ℂ ground U).hom.toAlgebra
    Ω[Γ(X, U)⁄ℂ] →ₗ[ℂ] holomorphicCotangentSections c (normalizationComplexOpen U) := by
  letI : Algebra ℂ Γ(X, U) := (schemeSectionsGroundHom ℂ ground U).hom.toAlgebra
  let B := Γ(X, U)
  let C := holomorphicCotangentSections c (normalizationComplexOpen U)
  let D := KaehlerDifferential.D ℂ B
  let ω (α : Ω[B⁄ℂ]) (i : Z) (x : cotangentChartDomain c (normalizationComplexOpen U) i) :=
    normalizationAffineCotangentFiberMap hU i x.val x.property α
  have hGen (r : B) : ω (D r) = (normalizationAffineSectionDifferential hU r).val := by
    funext i x
    letI : Module B (V →L[ℂ] ℂ) :=
      Module.compHom _ (normalizationAffineOpenEvaluation hU ((c i).symm x.val) x.property.2)
    letI : IsScalarTower ℂ B (V →L[ℂ] ℂ) := IsScalarTower.of_algebraMap_smul fun a v => by
      change normalizationAffineOpenEvaluation hU ((c i).symm x.val) x.property.2
        (schemeSectionsGroundHom ℂ ground U a) • v = a • v
      exact congrArg (fun t : ℂ => t • v)
        (affineEvaluation_ground_apply hU ((c i).symm x.val) x.property.2 a)
    change (normalizationAffineChartDerivation hU i x.val x.property).liftKaehlerDifferential
      (KaehlerDifferential.D ℂ B r) = fderiv ℂ (chartFunction hU r i) x.val
    rw [Derivation.liftKaehlerDifferential_comp_D]
    rfl
  have hZero : ω 0 = 0 := by
    funext i x
    letI : Module B (V →L[ℂ] ℂ) :=
      Module.compHom _ (normalizationAffineOpenEvaluation hU ((c i).symm x.val) x.property.2)
    exact (normalizationAffineCotangentFiberMap hU i x.val x.property).map_zero
  have hAdd (α β : Ω[B⁄ℂ]) : ω (α + β) = ω α + ω β := by
    funext i x
    letI : Module B (V →L[ℂ] ℂ) :=
      Module.compHom _ (normalizationAffineOpenEvaluation hU ((c i).symm x.val) x.property.2)
    exact (normalizationAffineCotangentFiberMap hU i x.val x.property).map_add α β
  have hSmul (r : B) (α : Ω[B⁄ℂ]) (i : Z)
      (x : cotangentChartDomain c (normalizationComplexOpen U) i) :
      ω (r • α) i x = chartFunction hU r i x.val • ω α i x := by
    letI : Module B (V →L[ℂ] ℂ) :=
      Module.compHom _ (normalizationAffineOpenEvaluation hU ((c i).symm x.val) x.property.2)
    change normalizationAffineCotangentFiberMap hU i x.val x.property (r • α) =
      chartFunction hU r i x.val • normalizationAffineCotangentFiberMap hU i x.val x.property α
    rw [(normalizationAffineCotangentFiberMap hU i x.val x.property).map_smul,
      chartFunction_eq_eval hU r i x.val x.property.2]
    rfl
  have hMem (α : Ω[B⁄ℂ]) : ω α ∈ C := by
    have hα : α ∈ Submodule.span B (Set.range D) := by
      rw [KaehlerDifferential.span_range_derivation]
      exact Submodule.mem_top
    induction hα using Submodule.span_induction with
    | mem α hα =>
      obtain ⟨r, rfl⟩ := hα
      rw [hGen]
      exact (normalizationAffineSectionDifferential hU r).property
    | zero =>
      rw [hZero]
      exact C.zero_mem
    | add α β hα hβ ha hb =>
      rw [hAdd]
      exact C.add_mem ha hb
    | smul r α hα ha =>
      have h : ω (r • α) = (mulRegularSection hU r ⟨ω α, ha⟩).val := by
        funext i x
        exact hSmul r α i x
      rw [h]
      exact (mulRegularSection hU r ⟨ω α, ha⟩).property
  refine { toFun := fun α => ⟨ω α, hMem α⟩, map_add' := fun α β => Subtype.ext (hAdd α β), map_smul' := ?_ }
  intro k α
  apply Subtype.ext
  funext i x
  change ω ((schemeSectionsGroundHom ℂ ground U k) • α) i x = k • ω α i x
  rw [hSmul, chartFunction_eq_eval hU _ i x.val x.property.2, affineEvaluation_ground_apply]


private abbrev sectionAlgebra (U : X.Opens) : Algebra ℂ Γ(X, U) :=
  (schemeSectionsGroundHom ℂ ground U).hom.toAlgebra

private def restrictionAlgHom (h : W ≤ U) :
    letI := sectionAlgebra U
    letI := sectionAlgebra W
    Γ(X, U) →ₐ[ℂ] Γ(X, W) := by
  letI := sectionAlgebra U
  letI := sectionAlgebra W
  exact ⟨(X.presheaf.map (homOfLE h).op).hom, fun a =>
    ConcreteCategory.congr_hom (schemeSectionsGroundHom_naturality ℂ ground (homOfLE h).op) a⟩

set_option backward.isDefEq.respectTransparency false in
theorem normalizationAffineCotangentSection_D (hU : IsAffineOpen U) (r : Γ(X, U)) :
    letI := sectionAlgebra U
    normalizationAffineCotangentSection hU (KaehlerDifferential.D ℂ Γ(X, U) r) =
      normalizationAffineSectionDifferential hU r := by
  letI := sectionAlgebra U
  apply Subtype.ext
  funext i x
  letI : Module Γ(X, U) (V →L[ℂ] ℂ) :=
    Module.compHom _ (normalizationAffineOpenEvaluation hU ((c i).symm x.val) x.property.2)
  letI : IsScalarTower ℂ Γ(X, U) (V →L[ℂ] ℂ) := IsScalarTower.of_algebraMap_smul fun a v =>
    congrArg (fun t : ℂ => t • v)
      (affineEvaluation_ground_apply hU ((c i).symm x.val) x.property.2 a)
  change (normalizationAffineChartDerivation hU i x.val x.property).liftKaehlerDifferential
    (KaehlerDifferential.D ℂ Γ(X, U) r) = fderiv ℂ (chartFunction hU r i) x.val
  rw [Derivation.liftKaehlerDifferential_comp_D]
  rfl

private theorem normalizationAffineCotangentSection_smul (hU : IsAffineOpen U) (r : Γ(X, U)) :
    letI := sectionAlgebra U
    ∀ α : Ω[Γ(X, U)⁄ℂ], normalizationAffineCotangentSection hU (r • α) =
      mulRegularSection hU r (normalizationAffineCotangentSection hU α) := by
  letI := sectionAlgebra U
  intro α
  apply Subtype.ext
  funext i x
  letI : Module Γ(X, U) (V →L[ℂ] ℂ) :=
    Module.compHom _ (normalizationAffineOpenEvaluation hU ((c i).symm x.val) x.property.2)
  change normalizationAffineCotangentFiberMap hU i x.val x.property (r • α) =
    chartFunction hU r i x.val • normalizationAffineCotangentFiberMap hU i x.val x.property α
  rw [(normalizationAffineCotangentFiberMap hU i x.val x.property).map_smul,
    chartFunction_eq_eval hU r i x.val x.property.2]
  rfl

set_option maxHeartbeats 5600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The chart coefficients of an analytified regular differential are
analytic at each point of its affine complex open. -/
theorem normalizationAffineCotangentCoordinates_analyticAt
    (hU : IsAffineOpen U) (i : Z) (x : V)
    (hx : x ∈ cotangentChartDomain c (normalizationComplexOpen U) i) :
    letI := sectionAlgebra U
    ∀ α : Ω[Γ(X, U)⁄ℂ], AnalyticAt ℂ (holomorphicCotangentCoordinates c (normalizationComplexOpen U)
      (normalizationAffineCotangentSection hU α) i) x := by
  letI := sectionAlgebra U
  let D := KaehlerDifferential.D ℂ Γ(X, U)
  let U₀ := normalizationComplexOpen U
  let F (α : Ω[Γ(X, U)⁄ℂ]) := holomorphicCotangentCoordinates c U₀ (normalizationAffineCotangentSection hU α) i
  have hOpen := (cotangentChartDomain_open c U₀ i).eventually_mem hx
  intro α
  have hα : α ∈ Submodule.span Γ(X, U) (Set.range D) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  change AnalyticAt ℂ (F α) x
  induction hα using Submodule.span_induction with
  | mem α hα =>
    obtain ⟨r, rfl⟩ := hα
    apply (chartFunction_analyticAt hU r i x hx).fderiv.congr
    filter_upwards [hOpen] with y hy
    change fderiv ℂ (chartFunction hU r i) y =
      holomorphicCotangentCoordinates c U₀ (normalizationAffineCotangentSection hU (D r)) i y
    rw [normalizationAffineCotangentSection_D, holomorphicCotangentCoordinates_apply c U₀ _ i y hy]
    rfl
  | zero =>
    apply (analyticAt_const (v := (0 : V →L[ℂ] ℂ))).congr
    filter_upwards [hOpen] with y hy
    change _ = holomorphicCotangentCoordinates c U₀ (normalizationAffineCotangentSection hU 0) i y
    rw [map_zero, holomorphicCotangentCoordinates_apply c U₀ _ i y hy]
    rfl
  | add α β hα hβ ha hb =>
    apply (ha.add hb).congr
    filter_upwards [hOpen] with y hy
    change holomorphicCotangentCoordinates c U₀ _ i y + holomorphicCotangentCoordinates c U₀ _ i y =
      holomorphicCotangentCoordinates c U₀ (normalizationAffineCotangentSection hU (α + β)) i y
    rw [map_add, holomorphicCotangentCoordinates_apply c U₀ _ i y hy,
      holomorphicCotangentCoordinates_apply c U₀ _ i y hy, holomorphicCotangentCoordinates_apply c U₀ _ i y hy]
    rfl
  | smul r α hα ha =>
    apply ((chartFunction_analyticAt hU r i x hx).smul ha).congr
    filter_upwards [hOpen] with y hy
    change chartFunction hU r i y • F α y =
      holomorphicCotangentCoordinates c U₀ (normalizationAffineCotangentSection hU (r • α)) i y
    rw [normalizationAffineCotangentSection_smul, holomorphicCotangentCoordinates_apply c U₀ _ i y hy]
    change chartFunction hU r i y • holomorphicCotangentCoordinates c U₀ _ i y = _
    rw [holomorphicCotangentCoordinates_apply c U₀ _ i y hy]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Analytification of the algebraic first Chern cocycle is the
logarithmic derivative of the holomorphic transition function. -/
theorem normalizationAffineCotangentSection_unitDLog (hU : IsAffineOpen U) (r : Γ(X, U)ˣ)
    (i : Z) (x : cotangentChartDomain c (normalizationComplexOpen U) i) :
    letI := sectionAlgebra U
    (normalizationAffineCotangentSection hU (unitDLog ℂ r)).val i x =
      holomorphicLogarithmicDifferential (chartFunction hU r.val i) x.val := by
  letI := sectionAlgebra U
  unfold unitDLog
  rw [normalizationAffineCotangentSection_smul, normalizationAffineCotangentSection_D]
  change chartFunction hU (↑r⁻¹ : Γ(X, U)) i x.val • fderiv ℂ (chartFunction hU r.val i) x.val = _
  unfold holomorphicLogarithmicDifferential
  rw [chartFunction_eq_eval hU _ i x.val x.property.2, chartFunction_eq_eval hU r.val i x.val x.property.2]
  congr 1
  let e := normalizationAffineOpenEvaluation hU ((c i).symm x.val) x.property.2
  change e (↑r⁻¹ : Γ(X, U)) = (e (r : Γ(X, U)))⁻¹
  have hr : e (r : Γ(X, U)) ≠ 0 := (Units.map e.toMonoidHom r).ne_zero
  apply (mul_right_cancel₀ hr)
  rw [← map_mul, Units.inv_mul, map_one, inv_mul_cancel₀ hr]

set_option backward.isDefEq.respectTransparency false in
/-- The real metric potential associated to a regular frame transition
has (1,0) differential twice the analytified algebraic Chern form. -/
theorem normalizationAffineCotangentSection_logNormSq (hU : IsAffineOpen U) (r : Γ(X, U)ˣ)
    (i : Z) (x : cotangentChartDomain c (normalizationComplexOpen U) i) (a : V) :
    letI := sectionAlgebra U
    potentialComplexDifferential (fun y => Real.log (Complex.normSq (chartFunction hU r.val i y))) a x.val =
      2 * (normalizationAffineCotangentSection hU (unitDLog ℂ r)).val i x a := by
  letI := sectionAlgebra U
  have h₀ : chartFunction hU r.val i x.val ≠ 0 := by
    rw [chartFunction_eq_eval hU r.val i x.val x.property.2]
    exact (Units.map (normalizationAffineOpenEvaluation hU ((c i).symm x.val) x.property.2).toMonoidHom r).ne_zero
  rw [normalizationAffineCotangentSection_unitDLog]
  exact potentialComplexDifferential_log_normSq (chartFunction_analyticAt hU r.val i x.val x.property) h₀ a

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Affine analytification of cotangent sections commutes with restriction
of regular differentials to a smaller affine open. -/
theorem normalizationAffineCotangentSection_restrict (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (h : W ≤ U) :
    letI := sectionAlgebra U
    letI := sectionAlgebra W
    ∀ α : Ω[Γ(X, U)⁄ℂ],
      holomorphicCotangentRestrict c (normalizationComplexOpen_mono h)
        (normalizationAffineCotangentSection hU α) =
      normalizationAffineCotangentSection hW (cotangentOfAlgHom (restrictionAlgHom h) α) := by
  letI := sectionAlgebra U
  letI := sectionAlgebra W
  intro α
  let D := KaehlerDifferential.D ℂ Γ(X, U)
  let res := holomorphicCotangentRestrict c (normalizationComplexOpen_mono h)
  let a := normalizationAffineCotangentSection hU
  let b := normalizationAffineCotangentSection hW
  let j := cotangentOfAlgHom (restrictionAlgHom h)
  change res (a α) = b (j α)
  have hα : α ∈ Submodule.span Γ(X, U) (Set.range D) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  induction hα using Submodule.span_induction with
  | mem α hα =>
    obtain ⟨r, rfl⟩ := hα
    change holomorphicCotangentRestrict c (normalizationComplexOpen_mono h)
      (normalizationAffineCotangentSection hU (KaehlerDifferential.D ℂ Γ(X, U) r)) =
      normalizationAffineCotangentSection hW (cotangentOfAlgHom (restrictionAlgHom h)
        (KaehlerDifferential.D ℂ Γ(X, U) r))
    rw [normalizationAffineCotangentSection_D, cotangentOfAlgHom_D, normalizationAffineCotangentSection_D]
    exact normalizationAffineSectionDifferential_restrict hU hW h r
  | zero =>
    rw [a.map_zero, j.map_zero, b.map_zero, res.map_zero]
  | add α β hα hβ ha hb =>
    rw [a.map_add, j.map_add, b.map_add, res.map_add, ha, hb]
  | smul r α hα ha =>
    have hRes := cotangentOfAlgHom_smul (restrictionAlgHom h) r α
    change res (normalizationAffineCotangentSection hU (r • α)) =
      normalizationAffineCotangentSection hW (cotangentOfAlgHom (restrictionAlgHom h) (r • α))
    rw [hRes, normalizationAffineCotangentSection_smul, normalizationAffineCotangentSection_smul]
    apply Subtype.ext
    funext i x
    let y := (c i).symm x.val
    have hy : normalizationComplexPointSupport y ∈ W := x.property.2
    have hR : chartFunction hU r i x.val = chartFunction hW (restrictionAlgHom h r) i x.val := by
      rw [chartFunction_eq_eval hU r i x.val (h hy), chartFunction_eq_eval hW _ i x.val hy]
      exact (normalizationAffineOpenEvaluation_restrict hU hW h y hy r).symm
    change chartFunction hU r i x.val • (res (a α)).val i x =
      chartFunction hW (restrictionAlgHom h r) i x.val • (b (j α)).val i x
    rw [ha, hR]

end

end Uniruledness.AbelianCover
