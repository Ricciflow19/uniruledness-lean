import Uniruledness.AbelianCover.HermitianLogPotentialDolbeault
import Uniruledness.AbelianCover.HolomorphicCotangentPresheaf

/-!
# Holomorphic cotangent cocycles from local real potentials
-/

namespace Uniruledness.AbelianCover

open Filter TopologicalSpace
open scoped ContDiff Topology

noncomputable section

variable {M I : Type} [TopologicalSpace M] {n : ℕ}

theorem potentialComplexDifferential_sub {f g : (Fin n → ℂ) → ℝ} {x : (Fin n → ℂ)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : (Fin n → ℂ)) :
    potentialComplexDifferential (fun y => f y - g y) a x =
      potentialComplexDifferential f a x - potentialComplexDifferential g a x := by
  change potentialComplexDifferential (f - g) a x = _
  simp only [potentialComplexDifferential, fderiv_sub hf hg, sub_apply, Complex.ofReal_sub]
  ring

variable (c : I → OpenPartialHomeomorph M (Fin n → ℂ))

/-- The complex covector of a local real potential transforms by pullback. -/
theorem potentialComplexCovector_chartChange {U : Opens M} {p : M → ℝ}
    (hT : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
      DifferentiableAt ℂ ((c i).symm.trans (c j)) x)
    (hp : ∀ i x, x ∈ cotangentChartDomain c U i →
      DifferentiableAt ℝ (p ∘ (c i).symm) x)
    (i j : I) (x : (Fin n → ℂ)) (hx : x ∈ cotangentChartDomain c U i) (hj : (c i).symm x ∈ (c j).source) :
    potentialComplexCovector (p ∘ (c i).symm) x =
      (potentialComplexCovector (p ∘ (c j).symm) (c j ((c i).symm x))).comp
        (fderiv ℂ ((c i).symm.trans (c j)) x) := by
  let t := (c i).symm.trans (c j)
  have ht : x ∈ t.source := ⟨hx.1, hj⟩
  have hy : t x ∈ cotangentChartDomain c U j := by
    refine ⟨(c j).map_source hj, ?_⟩
    change (c j).symm (t x) ∈ U
    rw [show (c j).symm (t x) = (c i).symm x from (c j).left_inv hj]
    exact hx.2
  have hEq : p ∘ (c i).symm =ᶠ[𝓝 x] (p ∘ (c j).symm) ∘ t := by
    filter_upwards [t.open_source.eventually_mem ht] with y hy
    exact congrArg p ((c j).left_inv hy.2).symm
  ext a
  simp only [potentialComplexCovector_apply, ContinuousLinearMap.comp_apply]
  exact (potentialComplexDifferential_congr hEq a).trans
    (potentialComplexDifferential_comp (hp j (t x) hy) (hT i j x ht) a)

/-- A pluriharmonic real potential has a holomorphic (1,0) differential
on the open where its conjugate curvature vanishes. -/
def pluriharmonicPotentialCotangent (U : Opens M) (p : M → ℝ)
    (hT : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
      DifferentiableAt ℂ ((c i).symm.trans (c j)) x)
    (hp : ∀ i x, x ∈ cotangentChartDomain c U i → ContDiffAt ℝ 2 (p ∘ (c i).symm) x)
    (hFlat : ∀ i x, x ∈ cotangentChartDomain c U i → extDeriv (complexPotentialOneForm (p ∘ (c i).symm)) x = 0) :
    holomorphicCotangentSections c U :=
  holomorphicCotangentSectionOfCoefficients c U
    (fun i => potentialComplexCovector (p ∘ (c i).symm))
    (fun i x hx => (potentialComplexCovector_differentiableAt_of_curvature_eq_zero
      (hp i x hx) (hFlat i x hx)).differentiableWithinAt)
    (potentialComplexCovector_chartChange c hT (fun i x hx => (hp i x hx).differentiableAt (by norm_num)))

variable {J : Type} (U : J → Opens M) (p : J → M → ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- If local real potentials have equal conjugate curvature on their
overlaps, their differences define holomorphic cotangent cochains. -/
def potentialDifferenceCotangent
    (hT : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
      DifferentiableAt ℂ ((c i).symm.trans (c j)) x)
    (hp : ∀ j i x, x ∈ cotangentChartDomain c (U j) i → ContDiffAt ℝ 2 (p j ∘ (c i).symm) x)
    (hFlat : ∀ j l i x, x ∈ cotangentChartDomain c (U j ⊓ U l) i →
      extDeriv (complexPotentialOneForm ((fun q => p l q - p j q) ∘ (c i).symm)) x = 0)
    (j l : J) : holomorphicCotangentSections c (U j ⊓ U l) :=
  pluriharmonicPotentialCotangent c (U j ⊓ U l) (fun q => p l q - p j q) hT
    (fun i x hx => (hp l i x ⟨hx.1, hx.2.2⟩).sub (hp j i x ⟨hx.1, hx.2.1⟩))
    (hFlat j l)

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- On triple overlaps, the covectors of differences of local
potentials satisfy the degree-one Čech cocycle identity. -/
theorem potentialDifferenceCotangent_cocycle
    (hT : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
      DifferentiableAt ℂ ((c i).symm.trans (c j)) x)
    (hp : ∀ j i x, x ∈ cotangentChartDomain c (U j) i → ContDiffAt ℝ 2 (p j ∘ (c i).symm) x)
    (hFlat : ∀ j l i x, x ∈ cotangentChartDomain c (U j ⊓ U l) i →
      extDeriv (complexPotentialOneForm ((fun q => p l q - p j q) ∘ (c i).symm)) x = 0)
    (j l m : J) :
    let W := U j ⊓ U l ⊓ U m
    let difference := potentialDifferenceCotangent c U p hT hp hFlat
    holomorphicCotangentRestrict c (show W ≤ U j ⊓ U l from inf_le_left) (difference j l) +
      holomorphicCotangentRestrict c (show W ≤ U l ⊓ U m from
        le_inf (inf_le_left.trans inf_le_right) inf_le_right) (difference l m) =
      holomorphicCotangentRestrict c (show W ≤ U j ⊓ U m from
        le_inf (inf_le_left.trans inf_le_left) inf_le_right) (difference j m) := by
  apply Subtype.ext
  funext i x
  ext a
  have hD (k : J) (hx : (c i).symm x.val ∈ U k) :
      DifferentiableAt ℝ (p k ∘ (c i).symm) x.val :=
    (hp k i x.val ⟨x.property.1, hx⟩).differentiableAt (by norm_num)
  have hJ := hD j x.property.2.1.1
  have hL := hD l x.property.2.1.2
  have hM := hD m x.property.2.2
  let d (k : J) := potentialComplexDifferential (p k ∘ (c i).symm) a x.val
  change
    potentialComplexCovector (fun y => p l ((c i).symm y) - p j ((c i).symm y)) x.val a +
    potentialComplexCovector (fun y => p m ((c i).symm y) - p l ((c i).symm y)) x.val a =
    potentialComplexCovector (fun y => p m ((c i).symm y) - p j ((c i).symm y)) x.val a
  simp only [potentialComplexCovector_apply]
  simp only [Function.comp_def] at hJ hL hM
  rw [potentialComplexDifferential_sub hL hJ, potentialComplexDifferential_sub hM hL,
    potentialComplexDifferential_sub hM hJ]
  change (d l - d j) + (d m - d l) = d m - d j
  abel

end

end Uniruledness.AbelianCover
