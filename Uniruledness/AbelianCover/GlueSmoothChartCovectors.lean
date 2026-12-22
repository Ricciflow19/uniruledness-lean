import Uniruledness.AbelianCover.HolomorphicCotangentPresheaf

/-!
# Gluing compatible smooth complex covectors on an open cover
-/

namespace Uniruledness.AbelianCover

open TopologicalSpace Filter
open scoped ContDiff Topology

noncomputable section

variable {M I J : Type} [TopologicalSpace M] {n : ℕ}

private abbrev V (n : ℕ) := Fin n → ℂ

/-- A compatible family of smooth complex covectors on a covering family
glues to a smooth family on the full atlas. -/
theorem exists_gluedSmoothComplexChartCovectors
    (c : I → OpenPartialHomeomorph M (V n)) (U : J → Opens M) (hU : iSup U = ⊤)
    (b : J → I → V n → V n →L[ℂ] ℂ)
    (hSmooth : ∀ j i x, x ∈ cotangentChartDomain c (U j) i → ContDiffAt ℝ ∞ (b j i) x)
    (hAgree : ∀ j l i x, x ∈ cotangentChartDomain c (U j ⊓ U l) i → b j i x = b l i x)
    (hChart : ∀ j i k x, x ∈ cotangentChartDomain c (U j) i → (c i).symm x ∈ (c k).source →
      b j i x = (b j k (c k ((c i).symm x))).comp (fderiv ℂ ((c i).symm.trans (c k)) x)) :
    ∃ B : I → V n → V n →L[ℂ] ℂ,
      (∀ j i x, x ∈ cotangentChartDomain c (U j) i → B i x = b j i x) ∧
      (∀ i, ContDiffOn ℝ ∞ (B i) (c i).target) ∧
      (∀ i k x, x ∈ ((c i).symm.trans (c k)).source →
        B i x = (B k (((c i).symm.trans (c k)) x)).comp (fderiv ℂ ((c i).symm.trans (c k)) x)) := by
  classical
  have hIndex (q : M) : ∃ j, q ∈ U j := by
    apply Opens.mem_iSup.mp
    rw [hU]
    trivial
  choose j hj using hIndex
  let B (i : I) (x : V n) := b (j ((c i).symm x)) i x
  have hLocal (l : J) (i : I) (x : V n) (hx : x ∈ cotangentChartDomain c (U l) i) :
      B i x = b l i x :=
    hAgree _ l i x ⟨hx.1, hj _, hx.2⟩
  refine ⟨B, hLocal, ?_, ?_⟩
  · intro i x hx
    let l := j ((c i).symm x)
    have hIn : x ∈ cotangentChartDomain c (U l) i := ⟨hx, hj _⟩
    have hNear : B i =ᶠ[𝓝 x] b l i := by
      filter_upwards [(cotangentChartDomain_open c (U l) i).eventually_mem hIn] with y hy
      exact hLocal l i y hy
    exact ((hSmooth l i x hIn).congr_of_eventuallyEq hNear).contDiffWithinAt
  · intro i k x hx
    let l := j ((c i).symm x)
    let T := (c i).symm.trans (c k)
    have hi : x ∈ cotangentChartDomain c (U l) i := ⟨hx.1, hj _⟩
    have hxk : (c i).symm x ∈ (c k).source := hx.2
    have hk : T x ∈ cotangentChartDomain c (U l) k := by
      refine ⟨(c k).map_source hxk, ?_⟩
      change (c k).symm (c k ((c i).symm x)) ∈ U l
      rw [(c k).left_inv hxk]
      exact hi.2
    exact (hLocal l i x hi).trans
      ((hChart l i k x hi hxk).trans (congrArg (fun A => A.comp (fderiv ℂ T x)) (hLocal l k (T x) hk).symm))

end

end Uniruledness.AbelianCover
