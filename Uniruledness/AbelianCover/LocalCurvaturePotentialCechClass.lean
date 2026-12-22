import Uniruledness.AbelianCover.PluriharmonicPotentialCotangent
import Uniruledness.AbelianCover.CotangentCechCoverRefinement
import Uniruledness.AbelianCover.TopologicalModuleCechSections

/-!
# The Čech class of local potentials for a real curvature form
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff

noncomputable section

variable {M I J : Type} [TopologicalSpace M] {n : ℕ}

theorem extDeriv_complexPotentialOneForm_sub {f g : (Fin n → ℂ) → ℝ} {x : (Fin n → ℂ)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    extDeriv (complexPotentialOneForm (fun y => f y - g y)) x =
      extDeriv (complexPotentialOneForm f) x - extDeriv (complexPotentialOneForm g) x := by
  have hEq : (fun y => f y - g y) = fun y => f y + (-1 : ℝ) * g y := by
    funext y
    rw [neg_one_mul, sub_eq_add_neg]
  rw [hEq, extDeriv_complexPotentialOneForm_add hf (contDiffAt_const.mul hg),
    extDeriv_complexPotentialOneForm_const_mul, neg_one_smul, sub_eq_add_neg]
  exact hg

variable (c : I → OpenPartialHomeomorph M (Fin n → ℂ)) (U : J → Opens M)
variable (η : I → (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)

/-- Real local functions on an open family whose conjugate curvature
is the restriction of a given real two-form. -/
structure LocalCurvaturePotentials where
  potential : J → M → ℝ
  smooth : ∀ j i x, x ∈ cotangentChartDomain c (U j) i →
    ContDiffAt ℝ 2 (potential j ∘ (c i).symm) x
  curvature : ∀ j i x, x ∈ cotangentChartDomain c (U j) i →
    extDeriv (complexPotentialOneForm (potential j ∘ (c i).symm)) x = η i x

variable {c U η}

private theorem LocalCurvaturePotentials.difference_flat (p : LocalCurvaturePotentials c U η)
    (j l : J) (i : I) (x : (Fin n → ℂ)) (hx : x ∈ cotangentChartDomain c (U j ⊓ U l) i) :
    extDeriv (complexPotentialOneForm ((fun q => p.potential l q - p.potential j q) ∘ (c i).symm)) x = 0 := by
  have hj : x ∈ cotangentChartDomain c (U j) i := ⟨hx.1, hx.2.1⟩
  have hl : x ∈ cotangentChartDomain c (U l) i := ⟨hx.1, hx.2.2⟩
  change extDeriv (complexPotentialOneForm
    (fun y => (p.potential l ∘ (c i).symm) y - (p.potential j ∘ (c i).symm) y)) x = 0
  rw [extDeriv_complexPotentialOneForm_sub (p.smooth l i x hl) (p.smooth j i x hj),
    p.curvature l i x hl, p.curvature j i x hj, sub_self]

variable [DecidableEq J]
variable (hT : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
  DifferentiableAt ℂ ((c i).symm.trans (c j)) x)

private abbrev cotangentDifference (p : LocalCurvaturePotentials c U η) :=
  potentialDifferenceCotangent c U p.potential hT p.smooth p.difference_flat

omit [DecidableEq J] in
private theorem cotangentDifference_isCocycle (p : LocalCurvaturePotentials c U η) (j l m : J) :
    holomorphicCotangentRestrict c (show U j ⊓ U l ⊓ U m ≤ U j ⊓ U m from
      le_inf (inf_le_left.trans inf_le_left) inf_le_right) (cotangentDifference hT p j m) =
    holomorphicCotangentRestrict c (show U j ⊓ U l ⊓ U m ≤ U j ⊓ U l from inf_le_left)
      (cotangentDifference hT p j l) +
    holomorphicCotangentRestrict c (show U j ⊓ U l ⊓ U m ≤ U l ⊓ U m from
      le_inf (inf_le_left.trans inf_le_right) inf_le_right) (cotangentDifference hT p l m) :=
  (potentialDifferenceCotangent_cocycle c U p.potential hT p.smooth p.difference_flat j l m).symm

/-- The holomorphic cocycle obtained by taking the complex differentials
of the differences of local potentials. -/
def localCurvaturePotentialCechCycle (p : LocalCurvaturePotentials c U η) :
    (modulePresheafCechDifferentialOne (holomorphicCotangentPresheaf c) U).ker :=
  topologicalModuleCechOneCycle (T := TopCat.of M) U (holomorphicCotangentPresheaf c)
    (cotangentDifference hT p) (cotangentDifference_isCocycle hT p)

set_option backward.isDefEq.respectTransparency false in
theorem localCurvaturePotentialCechCycle_overlap_apply (p : LocalCurvaturePotentials c U η)
    (j l : J) (i : I) (x : cotangentChartDomain c (U j ⊓ U l) i) :
    let b : holomorphicCotangentSections c (U j ⊓ U l) :=
      topologicalModuleCechCycleToOverlaps (T := TopCat.of M) U (holomorphicCotangentPresheaf c)
        (localCurvaturePotentialCechCycle hT p) j l
    b.val i x =
      potentialComplexCovector (fun y => p.potential l ((c i).symm y) - p.potential j ((c i).symm y)) x := by
  change
    (topologicalModuleCechCycleToOverlaps (T := TopCat.of M) U (holomorphicCotangentPresheaf c)
      (localCurvaturePotentialCechCycle hT p) j l : holomorphicCotangentSections c (U j ⊓ U l)).val i x = _
  let P : TopCat.Presheaf (ModuleCat ℂ) (TopCat.of M) := holomorphicCotangentPresheaf c
  have h := topologicalModuleCechCycleToOverlaps_apply (T := TopCat.of M) U P
    (cotangentDifference hT p) (cotangentDifference_isCocycle hT p)
  exact congrArg (fun a : ∀ j l, P.obj (op (U j ⊓ U l)) =>
    (a j l : holomorphicCotangentSections c (U j ⊓ U l)).val i x) h

set_option maxHeartbeats 5500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Local potentials for a real two-form determine a degree-one
holomorphic cotangent Čech class. -/
def localCurvaturePotentialCechClass (p : LocalCurvaturePotentials c U η) :
    ModulePresheafCechHOne (holomorphicCotangentPresheaf c) U :=
  Submodule.Quotient.mk (localCurvaturePotentialCechCycle hT p)

set_option maxHeartbeats 5700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The holomorphic cotangent class on a fixed open family is
independent of the choice of potentials for the same curvature. -/
theorem localCurvaturePotentialCechClass_eq (p q : LocalCurvaturePotentials c U η) :
    localCurvaturePotentialCechClass hT p = localCurvaturePotentialCechClass hT q := by
  let a (j : J) : holomorphicCotangentSections c (U j) :=
    pluriharmonicPotentialCotangent c (U j) (fun z => p.potential j z - q.potential j z) hT
      (fun i x hx => (p.smooth j i x hx).sub (q.smooth j i x hx)) (by
        intro i x hx
        change extDeriv (complexPotentialOneForm
          (fun y => (p.potential j ∘ (c i).symm) y - (q.potential j ∘ (c i).symm) y)) x = 0
        rw [extDeriv_complexPotentialOneForm_sub (p.smooth j i x hx) (q.smooth j i x hx),
          p.curvature j i x hx, q.curvature j i x hx, sub_self])
  apply topologicalModuleCechOneCycle_class_eq_of_boundary (T := TopCat.of M) U (holomorphicCotangentPresheaf c)
    (cotangentDifference hT q) (cotangentDifference hT p)
    (cotangentDifference_isCocycle hT q) (cotangentDifference_isCocycle hT p) a
  intro j l
  apply Subtype.ext
  funext i x
  ext v
  have hj : x.val ∈ cotangentChartDomain c (U j) i := ⟨x.property.1, x.property.2.1⟩
  have hl : x.val ∈ cotangentChartDomain c (U l) i := ⟨x.property.1, x.property.2.2⟩
  have hPj := (p.smooth j i x.val hj).differentiableAt (by norm_num)
  have hPl := (p.smooth l i x.val hl).differentiableAt (by norm_num)
  have hQj := (q.smooth j i x.val hj).differentiableAt (by norm_num)
  have hQl := (q.smooth l i x.val hl).differentiableAt (by norm_num)
  change
    potentialComplexCovector (fun y => p.potential l ((c i).symm y) - p.potential j ((c i).symm y)) x.val v -
      potentialComplexCovector (fun y => q.potential l ((c i).symm y) - q.potential j ((c i).symm y)) x.val v =
      potentialComplexCovector (fun y => p.potential l ((c i).symm y) - q.potential l ((c i).symm y)) x.val v -
        potentialComplexCovector (fun y => p.potential j ((c i).symm y) - q.potential j ((c i).symm y)) x.val v
  simp only [potentialComplexCovector_apply]
  simp only [Function.comp_def] at hPj hPl hQj hQl
  rw [potentialComplexDifferential_sub hPl hPj, potentialComplexDifferential_sub hQl hQj,
    potentialComplexDifferential_sub hPl hQl, potentialComplexDifferential_sub hPj hQj]
  abel

variable {L : Type} [DecidableEq L]

/-- Restrict local potentials along a refinement of open families. -/
def LocalCurvaturePotentials.refine {V : L → Opens M} (ρ : L → J) (hρ : ∀ l, V l ≤ U (ρ l))
    (p : LocalCurvaturePotentials c U η) : LocalCurvaturePotentials c V η where
  potential l := p.potential (ρ l)
  smooth l i x hx := p.smooth (ρ l) i x (cotangentChartDomain_mono c (hρ l) i hx)
  curvature l i x hx := p.curvature (ρ l) i x (cotangentChartDomain_mono c (hρ l) i hx)

set_option maxHeartbeats 6100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting local potentials gives the restriction of their
holomorphic Čech class to the same refinement. -/
theorem localCurvaturePotentialCechClass_refinement {V : L → Opens M} (ρ : L → J)
    (hρ : ∀ l, V l ≤ U (ρ l)) (p : LocalCurvaturePotentials c U η) :
    modulePresheafCechRefinementHOne (holomorphicCotangentPresheaf c) U V ρ hρ
      (localCurvaturePotentialCechClass hT p) =
      localCurvaturePotentialCechClass hT (p.refine ρ hρ) := by
  let P : TopCat.Presheaf (ModuleCat ℂ) (TopCat.of M) := holomorphicCotangentPresheaf c
  let q := p.refine ρ hρ
  let b := topologicalModuleCechOneCycle (T := TopCat.of M) U P
    (cotangentDifference hT p) (cotangentDifference_isCocycle hT p)
  let d := topologicalModuleCechOneCycle (T := TopCat.of M) V P
    (cotangentDifference hT q) (cotangentDifference_isCocycle hT q)
  change modulePresheafCechRefinementHOne P U V ρ hρ (Submodule.Quotient.mk b) = Submodule.Quotient.mk d
  rw [modulePresheafCechRefinementHOne_apply_mk]
  apply congrArg Submodule.Quotient.mk
  apply topologicalModuleCechOneCycle_refinement (T := TopCat.of M) U P V ρ hρ
  intro j k
  apply Subtype.ext
  funext i x
  rfl

end

end Uniruledness.AbelianCover
