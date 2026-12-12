import Uniruledness.AbelianCover.LocalCurvaturePotentialCechClass

/-!
# Linear operations on local real curvature potentials
-/

namespace Uniruledness.AbelianCover

open CategoryTheory TopologicalSpace
open scoped ContDiff

noncomputable section

variable {M I J : Type} [TopologicalSpace M] {n : ℕ}
  {c : I → OpenPartialHomeomorph M (Fin n → ℂ)}
  {U : J → Opens M}
  {η ζ : I → (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ}

/-- Local potentials on the same cover add pointwise. -/
def LocalCurvaturePotentials.add (p : LocalCurvaturePotentials c U η) (q : LocalCurvaturePotentials c U ζ) :
    LocalCurvaturePotentials c U (η + ζ) where
  potential j x := p.potential j x + q.potential j x
  smooth j i x hx := (p.smooth j i x hx).add (q.smooth j i x hx)
  curvature j i x hx := by
    change extDeriv (complexPotentialOneForm
      (fun y => (p.potential j ∘ (c i).symm) y + (q.potential j ∘ (c i).symm) y)) x = η i x + ζ i x
    rw [extDeriv_complexPotentialOneForm_add (p.smooth j i x hx) (q.smooth j i x hx),
      p.curvature j i x hx, q.curvature j i x hx]

/-- Scaling a local potential scales its curvature by the same real constant. -/
def LocalCurvaturePotentials.smul (r : ℝ) (p : LocalCurvaturePotentials c U η) :
    LocalCurvaturePotentials c U (r • η) where
  potential j x := r * p.potential j x
  smooth j i x hx := contDiffAt_const.mul (p.smooth j i x hx)
  curvature j i x hx := by
    change extDeriv (complexPotentialOneForm
      (fun y => r * (p.potential j ∘ (c i).symm) y)) x = r • η i x
    rw [extDeriv_complexPotentialOneForm_const_mul r (p.smooth j i x hx), p.curvature j i x hx]

theorem potentialComplexDifferential_const_mul {f : (Fin n → ℂ) → ℝ} {x : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f x) (r : ℝ) (v : Fin n → ℂ) :
    potentialComplexDifferential (fun y => r * f y) v x =
      (r : ℂ) * potentialComplexDifferential f v x := by
  rw [potentialComplexDifferential, (hf.hasFDerivAt.const_mul r).fderiv]
  simp only [potentialComplexDifferential, _root_.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

variable [DecidableEq J]
variable (hT : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
  DifferentiableAt ℂ ((c i).symm.trans (c j)) x)

set_option maxHeartbeats 4700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Čech curvature class is additive for potentials on one cover. -/
theorem localCurvaturePotentialCechClass_add
    (p : LocalCurvaturePotentials c U η) (q : LocalCurvaturePotentials c U ζ) :
    localCurvaturePotentialCechClass hT (p.add q) =
      localCurvaturePotentialCechClass hT p + localCurvaturePotentialCechClass hT q := by
  let P : TopCat.Presheaf (ModuleCat ℂ) (TopCat.of M) := holomorphicCotangentPresheaf c
  let d := cechOneBoundaries (modulePresheafCechDifferentialZero P U)
    (modulePresheafCechDifferentialOne P U) (modulePresheafCech_square P U)
  let k := d.range.mkQ
  change k (localCurvaturePotentialCechCycle hT (p.add q)) =
    k (localCurvaturePotentialCechCycle hT p) + k (localCurvaturePotentialCechCycle hT q)
  rw [← map_add]
  apply congrArg k
  apply topologicalModuleCechCycleToOverlaps_injective U P
  rw [map_add]
  funext j l
  apply Subtype.ext
  funext i x
  have hj : x.val ∈ cotangentChartDomain c (U j) i := ⟨x.property.1, x.property.2.1⟩
  have hl : x.val ∈ cotangentChartDomain c (U l) i := ⟨x.property.1, x.property.2.2⟩
  have hpj := (p.smooth j i x.val hj).differentiableAt (by norm_num)
  have hpl := (p.smooth l i x.val hl).differentiableAt (by norm_num)
  have hqj := (q.smooth j i x.val hj).differentiableAt (by norm_num)
  have hql := (q.smooth l i x.val hl).differentiableAt (by norm_num)
  simp only [Function.comp_def] at hpj hpl hqj hql
  let A := topologicalModuleCechCycleToOverlaps U P
  change (A (localCurvaturePotentialCechCycle hT (p.add q)) j l : holomorphicCotangentSections c (U j ⊓ U l)).val i x =
      (A (localCurvaturePotentialCechCycle hT p) j l : holomorphicCotangentSections c (U j ⊓ U l)).val i x +
      (A (localCurvaturePotentialCechCycle hT q) j l : holomorphicCotangentSections c (U j ⊓ U l)).val i x
  rw [localCurvaturePotentialCechCycle_overlap_apply, localCurvaturePotentialCechCycle_overlap_apply,
    localCurvaturePotentialCechCycle_overlap_apply]
  ext v
  simp only [potentialComplexCovector_apply, add_apply, LocalCurvaturePotentials.add]
  have hL : DifferentiableAt ℝ (fun y => p.potential l ((c i).symm y) + q.potential l ((c i).symm y)) x.val :=
    hpl.add hql
  have hJ : DifferentiableAt ℝ (fun y => p.potential j ((c i).symm y) + q.potential j ((c i).symm y)) x.val :=
    hpj.add hqj
  rw [potentialComplexDifferential_sub hL hJ,
    potentialComplexDifferential_add hpl hql, potentialComplexDifferential_add hpj hqj,
    potentialComplexDifferential_sub hpl hpj, potentialComplexDifferential_sub hql hqj]
  abel

set_option maxHeartbeats 4700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Real scaling of the curvature scales the Čech class by the associated complex scalar. -/
theorem localCurvaturePotentialCechClass_smul (r : ℝ) (p : LocalCurvaturePotentials c U η) :
    localCurvaturePotentialCechClass hT (p.smul r) =
      (r : ℂ) • localCurvaturePotentialCechClass hT p := by
  let P : TopCat.Presheaf (ModuleCat ℂ) (TopCat.of M) := holomorphicCotangentPresheaf c
  let d := cechOneBoundaries (modulePresheafCechDifferentialZero P U)
    (modulePresheafCechDifferentialOne P U) (modulePresheafCech_square P U)
  let k := d.range.mkQ
  change k (localCurvaturePotentialCechCycle hT (p.smul r)) = (r : ℂ) • k (localCurvaturePotentialCechCycle hT p)
  rw [← map_smul]
  apply congrArg k
  apply topologicalModuleCechCycleToOverlaps_injective U P
  rw [map_smul]
  funext j l
  apply Subtype.ext
  funext i x
  have hj : x.val ∈ cotangentChartDomain c (U j) i := ⟨x.property.1, x.property.2.1⟩
  have hl : x.val ∈ cotangentChartDomain c (U l) i := ⟨x.property.1, x.property.2.2⟩
  have hpj := (p.smooth j i x.val hj).differentiableAt (by norm_num)
  have hpl := (p.smooth l i x.val hl).differentiableAt (by norm_num)
  simp only [Function.comp_def] at hpj hpl
  let A := topologicalModuleCechCycleToOverlaps U P
  change (A (localCurvaturePotentialCechCycle hT (p.smul r)) j l : holomorphicCotangentSections c (U j ⊓ U l)).val i x =
      (r : ℂ) • (A (localCurvaturePotentialCechCycle hT p) j l : holomorphicCotangentSections c (U j ⊓ U l)).val i x
  rw [localCurvaturePotentialCechCycle_overlap_apply, localCurvaturePotentialCechCycle_overlap_apply]
  ext v
  simp only [potentialComplexCovector_apply, _root_.smul_apply, smul_eq_mul, LocalCurvaturePotentials.smul]
  have hL : DifferentiableAt ℝ (fun y => r * p.potential l ((c i).symm y)) x.val := hpl.const_mul r
  have hJ : DifferentiableAt ℝ (fun y => r * p.potential j ((c i).symm y)) x.val := hpj.const_mul r
  rw [potentialComplexDifferential_sub hL hJ,
    potentialComplexDifferential_const_mul hpl, potentialComplexDifferential_const_mul hpj,
    potentialComplexDifferential_sub hpl hpj, mul_sub]

end

end Uniruledness.AbelianCover
