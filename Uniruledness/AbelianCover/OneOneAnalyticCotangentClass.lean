import Uniruledness.AbelianCover.LocalCurvaturePotentialDerivedClass
import Uniruledness.AbelianCover.LocalCurvaturePotentialOperations
import Uniruledness.AbelianCover.LocalOneOnePotentialCover

/-!
# The analytic cotangent class of a closed real (1,1) form
-/

namespace Uniruledness.AbelianCover

open CategoryTheory TopologicalSpace

noncomputable section

variable {M : Type} [TopologicalSpace M] [CompactSpace M] {n : ℕ}
variable (c : M → OpenPartialHomeomorph M (Fin n → ℂ))
variable (hSource : ∀ q, q ∈ (c q).source)
variable (hTrans : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
  AnalyticAt ℂ ((c i).symm.trans (c j)) x)

private abbrev OneOneForms := realOneOneChartForms c (holomorphicAtlasDerivative c)
private abbrev Sheaves := TopCat.Sheaf (ModuleCat ℂ) (TopCat.of M)
private abbrev Site := Opens.grothendieckTopology (TopCat.of M)

variable [HasSheafify (Site (M := M)) (ModuleCat ℂ)] [HasExt.{0} (Sheaves (M := M))]
variable [EnoughInjectives (Sheaves (M := M))]

/-- First analytic cohomology of the holomorphic cotangent sheaf of the atlas. -/
abbrev chartAnalyticCotangentHOne := topologicalModuleHOne (holomorphicCotangentSheaf c)
private abbrev holoDiff (i j : M) (x : Fin n → ℂ) (hx : x ∈ ((c i).symm.trans (c j)).source) :=
  (hTrans i j x hx).differentiableAt

private structure FiniteCurvaturePotentialPresentation (form : OneOneForms c) where
  index : Finset M
  opens : index → Opens M
  covers : iSup opens = ⊤
  potentials : LocalCurvaturePotentials c opens form.val.val

set_option backward.isDefEq.respectTransparency false in
private def chooseCurvaturePotentials (form : OneOneForms c) :
    FiniteCurvaturePotentialPresentation c form := by
  classical
  apply Classical.choice
  obtain ⟨s, U, hU, ⟨p⟩⟩ :=
    exists_finite_chartCurvaturePotentials c hSource hTrans form.val form.property
  exact ⟨⟨s, U, hU, p⟩⟩

/-- The canonical analytic cotangent class obtained from the differences
of smooth local real potentials. -/
def chartOneOneAnalyticCotangentClass (form : OneOneForms c) : chartAnalyticCotangentHOne c := by
  classical
  let P := chooseCurvaturePotentials c hSource hTrans form
  exact localCurvaturePotentialDerivedClass (holoDiff c hTrans) P.covers P.potentials

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Any finite presentation by local potentials computes the canonical
analytic cotangent class. -/
theorem chartOneOneAnalyticCotangentClass_eq_of_potentials {J : Type}
    [DecidableEq J] [Fintype J] {U : J → Opens M} (hU : iSup U = ⊤) (form : OneOneForms c)
    (p : LocalCurvaturePotentials c U form.val.val) :
    chartOneOneAnalyticCotangentClass c hSource hTrans form =
      localCurvaturePotentialDerivedClass (holoDiff c hTrans) hU p := by
  classical
  let P := chooseCurvaturePotentials c hSource hTrans form
  exact localCurvaturePotentialDerivedClass_eq (holoDiff c hTrans) P.covers hU P.potentials p


section Linear

scoped instance chartAnalyticCotangentHOneRealModule : Module ℝ (chartAnalyticCotangentHOne c) :=
  Module.compHom _ Complex.ofRealHom

scoped instance chartAnalyticCotangentHOneScalarTower : IsScalarTower ℝ ℂ (chartAnalyticCotangentHOne c) :=
  ⟨fun r z v => by
    change ((r : ℂ) * z) • v = (r : ℂ) • z • v
    exact mul_smul _ _ _⟩

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
theorem chartOneOneAnalyticCotangentClass_add (form other : OneOneForms c) :
    chartOneOneAnalyticCotangentClass c hSource hTrans (form + other) =
      chartOneOneAnalyticCotangentClass c hSource hTrans form +
        chartOneOneAnalyticCotangentClass c hSource hTrans other := by
  classical
  let P := chooseCurvaturePotentials c hSource hTrans form
  let Q := chooseCurvaturePotentials c hSource hTrans other
  let W (a : P.index × Q.index) := P.opens a.1 ⊓ Q.opens a.2
  have hW : iSup W = ⊤ := by
    apply top_unique
    intro x _
    have hP : x ∈ iSup P.opens := by rw [P.covers]; trivial
    have hQ : x ∈ iSup Q.opens := by rw [Q.covers]; trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hP
    obtain ⟨l, hl⟩ := Opens.mem_iSup.mp hQ
    exact Opens.mem_iSup.mpr ⟨(j, l), hj, hl⟩
  let p := P.potentials.refine (V := W) Prod.fst (fun _ => inf_le_left)
  let q := Q.potentials.refine (V := W) Prod.snd (fun _ => inf_le_right)
  let d := holoDiff c hTrans
  let K := chartOneOneAnalyticCotangentClass c hSource hTrans
  have hP : K form = localCurvaturePotentialDerivedClass d hW p :=
    chartOneOneAnalyticCotangentClass_eq_of_potentials c hSource hTrans hW form p
  have hQ : K other = localCurvaturePotentialDerivedClass d hW q :=
    chartOneOneAnalyticCotangentClass_eq_of_potentials c hSource hTrans hW other q
  have hSum : K (form + other) = localCurvaturePotentialDerivedClass d hW (p.add q) :=
    chartOneOneAnalyticCotangentClass_eq_of_potentials c hSource hTrans hW (form + other) (p.add q)
  have hAdd : localCurvaturePotentialDerivedClass d hW (p.add q) =
      localCurvaturePotentialDerivedClass d hW p + localCurvaturePotentialDerivedClass d hW q := by
    simp only [localCurvaturePotentialDerivedClass, localCurvaturePotentialCechClass_add, map_add]
  exact hSum.trans (hAdd.trans (congrArg₂ (· + ·) hP.symm hQ.symm))

set_option maxHeartbeats 6300000 in
set_option backward.isDefEq.respectTransparency false in
theorem chartOneOneAnalyticCotangentClass_smul (r : ℝ) (form : OneOneForms c) :
    chartOneOneAnalyticCotangentClass c hSource hTrans (r • form) =
      (r : ℂ) • chartOneOneAnalyticCotangentClass c hSource hTrans form := by
  classical
  let P := chooseCurvaturePotentials c hSource hTrans form
  let p := P.potentials
  let d := holoDiff c hTrans
  let K := chartOneOneAnalyticCotangentClass c hSource hTrans
  have hP : K form = localCurvaturePotentialDerivedClass d P.covers p :=
    chartOneOneAnalyticCotangentClass_eq_of_potentials c hSource hTrans P.covers form p
  have hScaled : K (r • form) = localCurvaturePotentialDerivedClass d P.covers (p.smul r) :=
    chartOneOneAnalyticCotangentClass_eq_of_potentials c hSource hTrans P.covers (r • form) (p.smul r)
  have hSmul : localCurvaturePotentialDerivedClass d P.covers (p.smul r) =
      (r : ℂ) • localCurvaturePotentialDerivedClass d P.covers p := by
    simp only [localCurvaturePotentialDerivedClass, localCurvaturePotentialCechClass_smul, map_smul]
  exact hScaled.trans (hSmul.trans (congrArg ((r : ℂ) • ·) hP.symm))

/-- Local potentials define a real-linear comparison from smooth
closed real (1,1) forms to first analytic cotangent cohomology. -/
def chartOneOneAnalyticCotangentLinearMap : OneOneForms c →ₗ[ℝ] chartAnalyticCotangentHOne c where
  toFun := chartOneOneAnalyticCotangentClass c hSource hTrans
  map_add' := chartOneOneAnalyticCotangentClass_add c hSource hTrans
  map_smul' := chartOneOneAnalyticCotangentClass_smul c hSource hTrans

end Linear

end

end Uniruledness.AbelianCover
