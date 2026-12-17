import Uniruledness.AbelianCover.LocalCurvaturePotentialCechClass
import Uniruledness.AbelianCover.TopologicalCechDerivedRefinement

/-!
# The derived cotangent class of a form admitting local potentials
-/

namespace Uniruledness.AbelianCover

open CategoryTheory TopologicalSpace

noncomputable section

variable {M I J L : Type} [TopologicalSpace M] {n : ℕ}
  {c : I → OpenPartialHomeomorph M (Fin n → ℂ)}
  {U : J → Opens M}
  {η : I → (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
  [DecidableEq J] [DecidableEq L]
variable (hT : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
  DifferentiableAt ℂ ((c i).symm.trans (c j)) x)

private abbrev Site := Opens.grothendieckTopology (TopCat.of M)
private abbrev Sheaves := TopCat.Sheaf (ModuleCat ℂ) (TopCat.of M)

variable [HasSheafify (Site (M := M)) (ModuleCat ℂ)] [HasExt.{0} (Sheaves (M := M))]
variable [EnoughInjectives (Sheaves (M := M))] [Fintype J] [Fintype L]

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Local potentials on a finite covering family determine a class
in first derived cohomology of the holomorphic cotangent sheaf. -/
def localCurvaturePotentialDerivedClass (hU : iSup U = ⊤) (p : LocalCurvaturePotentials c U η) :
    topologicalModuleHOne (holomorphicCotangentSheaf c) :=
  (topologicalModuleCechHOneToDerived (K := ℂ) (T := TopCat.of M) U (holomorphicCotangentSheaf c) hU).val
    (localCurvaturePotentialCechClass hT p)


set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The derived class of local potentials is unchanged on a refinement. -/
theorem localCurvaturePotentialDerivedClass_refinement {V : L → Opens M}
    (hU : iSup U = ⊤) (hV : iSup V = ⊤) (ρ : L → J) (hρ : ∀ l, V l ≤ U (ρ l))
    (p : LocalCurvaturePotentials c U η) :
    localCurvaturePotentialDerivedClass hT hV (p.refine ρ hρ) =
      localCurvaturePotentialDerivedClass hT hU p := by
  unfold localCurvaturePotentialDerivedClass
  let F : TopCat.Sheaf (ModuleCat ℂ) (TopCat.of M) := holomorphicCotangentSheaf c
  let a : ModulePresheafCechHOne F.obj U := localCurvaturePotentialCechClass hT p
  let b : ModulePresheafCechHOne F.obj V := localCurvaturePotentialCechClass hT (p.refine ρ hρ)
  let R := modulePresheafCechRefinementHOne F.obj U V ρ hρ
  let jU :=
    (topologicalModuleCechHOneToDerived (K := ℂ) (T := TopCat.of M) U F hU).val
  let jV :=
    (topologicalModuleCechHOneToDerived (K := ℂ) (T := TopCat.of M) V F hV).val
  change jV b = jU a
  have hR : R a = b := localCurvaturePotentialCechClass_refinement hT ρ hρ p
  have h₁ : jV b = jV (R a) := congrArg (fun y => jV y) hR.symm
  have h₂ : jV (R a) = jU a := topologicalModuleCechHOneToDerived_refinement (K := ℂ) (T := TopCat.of M) U V ρ hρ F hU hV a
  exact Eq.trans (b := jV (R a)) h₁ h₂

set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The derived class is independent of the choice of a finite
cover carrying local potentials, as well as of the potentials. -/
theorem localCurvaturePotentialDerivedClass_eq {V : L → Opens M}
    (hU : iSup U = ⊤) (hV : iSup V = ⊤)
    (p : LocalCurvaturePotentials c U η) (q : LocalCurvaturePotentials c V η) :
    localCurvaturePotentialDerivedClass hT hU p = localCurvaturePotentialDerivedClass hT hV q := by
  let W (a : J × L) := U a.1 ⊓ V a.2
  have hW : iSup W = ⊤ := by
    apply top_unique
    intro x _
    have h₁ : x ∈ iSup U := by rw [hU]; trivial
    have h₂ : x ∈ iSup V := by rw [hV]; trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp h₁
    obtain ⟨l, hl⟩ := Opens.mem_iSup.mp h₂
    exact Opens.mem_iSup.mpr ⟨(j, l), hj, hl⟩
  have h₁ (a : J × L) : W a ≤ U a.1 := inf_le_left
  have h₂ (a : J × L) : W a ≤ V a.2 := inf_le_right
  let p' : LocalCurvaturePotentials c W η := p.refine Prod.fst h₁
  let q' : LocalCurvaturePotentials c W η := q.refine Prod.snd h₂
  have hp : localCurvaturePotentialDerivedClass hT hW p' = localCurvaturePotentialDerivedClass hT hU p :=
    localCurvaturePotentialDerivedClass_refinement hT hU hW Prod.fst h₁ p
  have hq : localCurvaturePotentialDerivedClass hT hW q' = localCurvaturePotentialDerivedClass hT hV q :=
    localCurvaturePotentialDerivedClass_refinement hT hV hW Prod.snd h₂ q
  let jW := (topologicalModuleCechHOneToDerived (K := ℂ) (T := TopCat.of M) W (holomorphicCotangentSheaf c) hW).val
  have hpq : localCurvaturePotentialDerivedClass hT hW p' = localCurvaturePotentialDerivedClass hT hW q' :=
    congrArg jW (localCurvaturePotentialCechClass_eq hT p' q')
  exact hp.symm.trans (hpq.trans hq)

end

end Uniruledness.AbelianCover
