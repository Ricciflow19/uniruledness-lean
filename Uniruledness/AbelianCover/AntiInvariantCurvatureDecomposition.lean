import Uniruledness.AbelianCover.CorrectedCurvaturePotentialCovectors
import Uniruledness.AbelianCover.CorrectedCurvaturePotentialDerivatives
import Uniruledness.AbelianCover.HolomorphicAtlasExteriorDerivative

/-!
# Exact and anti-invariant parts of curvature classes in the kernel
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Complex Filter TopologicalSpace
open scoped ContDiff Topology

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℂ

variable {M K J : Type} [TopologicalSpace M] {n : ℕ}
  {c : K → OpenPartialHomeomorph M (V n)} {U : J → Opens M}

private abbrev Site := Opens.grothendieckTopology (TopCat.of M)
private abbrev Sheaves := TopCat.Sheaf (ModuleCat ℂ) (TopCat.of M)

private def realComponentChartOneForm (L : ℂ →L[ℝ] ℝ)
    (B : K → V n → V n →L[ℂ] ℂ) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) (c i).target)
    (hCompat : ∀ i k x, x ∈ ((c i).symm.trans (c k)).source →
      B i x = (B k (((c i).symm.trans (c k)) x)).comp (fderiv ℂ ((c i).symm.trans (c k)) x)) :
    smoothCompatibleChartForms c (holomorphicAtlasDerivative c) 1 := by
  refine ⟨fun i => complexCovectorRealOneForm L (B i), ?_⟩
  constructor
  · intro i
    change ContDiffOn ℝ ∞ ((complexCovectorRealOneFormMap (E := V n) L) ∘ B i) (c i).target
    exact (complexCovectorRealOneFormMap (E := V n) L).contDiff.comp_contDiffOn (hB i)
  intro i k x hx
  ext v
  change L (B i x (v 0)) = L (B k (((c i).symm.trans (c k)) x)
    ((fderiv ℂ ((c i).symm.trans (c k)) x) (v 0)))
  rw [hCompat i k x hx]
  rfl

variable [DecidableEq J] [Fintype J]
variable [HasSheafify (Site (M := M)) (ModuleCat ℂ)] [HasExt.{0} (Sheaves (M := M))]
variable [EnoughInjectives (Sheaves (M := M))]

private abbrev Closed := closedChartTwoForms c (holomorphicAtlasDerivative c)
private abbrev One := smoothCompatibleChartForms c (holomorphicAtlasDerivative c) 1

/-- A closed real two-form is anti-invariant if the complex structure
changes its sign on every chart. -/
def IsAntiInvariantChartTwoForm (α : Closed (c := c)) : Prop :=
  ∀ i x, x ∈ (c i).target → ∀ u v : V n, α.val i x ![I • u, I • v] = -α.val i x ![u, v]

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- When a complex combination of two analytic curvature classes
vanishes, each real curvature differs from an anti-invariant form
by the exterior derivative of a global smooth one-form. -/
theorem exists_antiInvariantCurvatureDecomposition
    (hTrans : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
      AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (hU : iSup U = ⊤) (η ζ : Closed (c := c))
    (p : LocalCurvaturePotentials c U η.val) (q : LocalCurvaturePotentials c U ζ.val)
    (hp : ∀ j i x, x ∈ cotangentChartDomain c (U j) i → ContDiffAt ℝ ∞ (p.potential j ∘ (c i).symm) x)
    (hq : ∀ j i x, x ∈ cotangentChartDomain c (U j) i → ContDiffAt ℝ ∞ (q.potential j ∘ (c i).symm) x)
    (hZero : localCurvaturePotentialDerivedClass (fun i j x hx => (hTrans i j x hx).differentiableAt) hU p +
      I • localCurvaturePotentialDerivedClass (fun i j x hx => (hTrans i j x hx).differentiableAt) hU q = 0) :
    ∃ (θ φ : One (c := c)) (α β : Closed (c := c)),
      η = closedChartTwoForm_of_oneForm hTrans θ + α ∧
      ζ = closedChartTwoForm_of_oneForm hTrans φ + β ∧
      IsAntiInvariantChartTwoForm α ∧ IsAntiInvariantChartTwoForm β := by
  let hDiff (i j : K) (x : V n) (hx : x ∈ ((c i).symm.trans (c j)).source) :=
    (hTrans i j x hx).differentiableAt
  obtain ⟨b, B, hLocal, hB, hCompat⟩ := exists_correctedCurvaturePotentialCovectors hDiff hU p q hp hq I hZero
  let θ := realComponentChartOneForm imCLM B hB hCompat
  let φ := -(realComponentChartOneForm reCLM B hB hCompat)
  let α := η - closedChartTwoForm_of_oneForm hTrans θ
  let β := ζ - closedChartTwoForm_of_oneForm hTrans φ
  have hη : η = closedChartTwoForm_of_oneForm hTrans θ + α := by
    change η = closedChartTwoForm_of_oneForm hTrans θ + (η - closedChartTwoForm_of_oneForm hTrans θ)
    abel
  have hζ : ζ = closedChartTwoForm_of_oneForm hTrans φ + β := by
    change ζ = closedChartTwoForm_of_oneForm hTrans φ + (ζ - closedChartTwoForm_of_oneForm hTrans φ)
    abel
  refine ⟨θ, φ, α, β, hη, hζ, ?_⟩
  have hLocalDeriv (i : K) (x : V n) (hx : x ∈ (c i).target) :
      ∃ (j : J) (hj : x ∈ cotangentChartDomain c (U j) i),
        let G := holomorphicCotangentCoordinates c (U j) (b j) i
        α.val i x = extDeriv (complexCovectorRealOneForm imCLM G) x ∧
          β.val i x = -extDeriv (complexCovectorRealOneForm reCLM G) x := by
    have hMem : (c i).symm x ∈ iSup U := by rw [hU]; trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hMem
    have hxj : x ∈ cotangentChartDomain c (U j) i := ⟨hx, hj⟩
    let G := holomorphicCotangentCoordinates c (U j) (b j) i
    let F := fun y => potentialComplexCovector (p.potential j ∘ (c i).symm) y +
      I • potentialComplexCovector (q.potential j ∘ (c i).symm) y - G y
    have hNear : B i =ᶠ[𝓝 x] F := by
      filter_upwards [(cotangentChartDomain_open c (U j) i).eventually_mem hxj] with y hy
      exact hLocal j i y hy
    have hNearL (L : ℂ →L[ℝ] ℝ) :
        complexCovectorRealOneForm L (B i) =ᶠ[𝓝 x] complexCovectorRealOneForm L F := by
      filter_upwards [hNear] with y hy
      exact congrArg (complexCovectorRealOneFormMap L) hy
    have hG := ((holomorphicCotangentCoordinates_differentiableOn c (U j) (b j) i) x hxj).differentiableAt
      ((cotangentChartDomain_open c (U j) i).mem_nhds hxj)
    have h := extDeriv_correctedComplexPotential_components (hp j i x hxj) (hq j i x hxj) hG
    refine ⟨j, hxj, ?_, ?_⟩
    · change η.val i x - extDeriv (complexCovectorRealOneForm imCLM (B i)) x =
        extDeriv (complexCovectorRealOneForm imCLM G) x
      rw [(hNearL imCLM).extDeriv_eq, h.1, p.curvature j i x hxj]
      abel
    · change ζ.val i x - extDeriv (fun y => -complexCovectorRealOneForm reCLM (B i) y) x =
        -extDeriv (complexCovectorRealOneForm reCLM G) x
      have hNeg : (fun y => -complexCovectorRealOneForm reCLM (B i) y) =
          (-1 : ℝ) • complexCovectorRealOneForm reCLM (B i) := by
        funext y
        exact (neg_one_smul ℝ _).symm
      rw [hNeg, extDeriv_smul, neg_one_smul, (hNearL reCLM).extDeriv_eq, h.2, q.curvature j i x hxj]
      abel
  constructor
  · intro i x hx u v
    obtain ⟨j, hj, hα, _⟩ := hLocalDeriv i x hx
    have hG := ((holomorphicCotangentCoordinates_differentiableOn c (U j) (b j) i) x hj).differentiableAt
      ((cotangentChartDomain_open c (U j) i).mem_nhds hj)
    rw [hα]
    exact extDeriv_complexCovectorRealOneForm_antiInvariant imCLM hG u v
  · intro i x hx u v
    obtain ⟨j, hj, _, hβ⟩ := hLocalDeriv i x hx
    have hG := ((holomorphicCotangentCoordinates_differentiableOn c (U j) (b j) i) x hj).differentiableAt
      ((cotangentChartDomain_open c (U j) i).mem_nhds hj)
    rw [hβ]
    simpa only [ContinuousAlternatingMap.neg_apply] using
      congrArg Neg.neg (extDeriv_complexCovectorRealOneForm_antiInvariant reCLM hG u v)

end

end Uniruledness.AbelianCover
