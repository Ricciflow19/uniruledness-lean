import Uniruledness.AbelianCover.HermitianLineDeRhamClass

/-!
# Expressing a Hermitian line metric in a second family of local frames
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {M E I J : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  {C : I ⊕ J → OpenPartialHomeomorph M E} {g : I ⊕ J → I ⊕ J → E → ℂ}
  {s : M → J}
  (hs : ∀ p, p ∈ (C (.inr (s p))).source)
  (hG : ∀ i j : I ⊕ J, ∀ x ∈ ((C i).symm.trans (C j)).source,
    AnalyticAt ℂ (g i j) x ∧ g i j x ≠ 0)
  (hcocycle : ∀ i j k p, p ∈ (C i).source → p ∈ (C j).source → p ∈ (C k).source →
    g i k (C i p) = g j k (C j p) * g i j (C i p))
  (hCD : ∀ (i : I) (j : J) x, x ∈ ((C (.inl i)).symm.trans (C (.inr j))).source →
    AnalyticAt ℂ ((C (.inl i)).symm.trans (C (.inr j))) x)

private abbrev c (i : I) := C (.inl i)
private abbrev d (j : J) := C (.inr j)

variable (n : ChartHermitianLineMetric (d (C := C)) (fun i j => g (.inr i) (.inr j)))

private def reframedLineDensity (i : I) (x : E) : ℝ :=
  let p := (c (C := C) i).symm x
  let j := s p
  n.density j (d (C := C) j p) * Complex.normSq (g (.inl i) (.inr j) x)

include hs hcocycle in
omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem reframedLineDensity_eq (i : I) (j : J) (p : M)
    (hi : p ∈ (c (C := C) i).source) (hj : p ∈ (d (C := C) j).source) :
    reframedLineDensity (s := s) n i (c (C := C) i p) =
      n.density j (d (C := C) j p) * Complex.normSq (g (.inl i) (.inr j) (c (C := C) i p)) := by
  let k := s p
  unfold reframedLineDensity
  rw [(c (C := C) i).left_inv hi]
  have hk : p ∈ (d (C := C) k).source := hs p
  have hC := hcocycle (.inl i) (.inr k) (.inr j) p hi hk hj
  have hN := n.transition k j p hk hj
  change n.density k (d (C := C) k p) * Complex.normSq (g (.inl i) (.inr k) (c (C := C) i p)) = _
  rw [hN, hC, map_mul, mul_assoc]

include hs hG hcocycle hCD in
set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Express the same Hermitian line metric in a family of additional charts.
The original chart family covers the space and the union carries a holomorphic cocycle. -/
def ChartHermitianLineMetric.reframeAtlas :
    ChartHermitianLineMetric (c (C := C)) (fun i j => g (.inl i) (.inl j)) where
  density := reframedLineDensity (s := s) n
  smooth i := by
    refine (c (C := C) i).open_target.contDiffOn_iff.mpr fun x hx => ?_
    let j := s ((c (C := C) i).symm x)
    let T := (c (C := C) i).symm.trans (d (C := C) j)
    have hT : x ∈ T.source := ⟨hx, hs _⟩
    have hY : T x ∈ (d (C := C) j).target := (T.map_source hT).1
    have hDiff := ((n.smooth j).contDiffAt ((d (C := C) j).open_target.mem_nhds hY)).comp x
      ((hCD i j x hT).contDiffAt.restrict_scalars ℝ : ContDiffAt ℝ ∞ T x)
    have hUnit : ContDiffAt ℝ ∞ (g (.inl i) (.inr j)) x := (hG _ _ x hT).1.contDiffAt.restrict_scalars ℝ
    have hRe := Complex.reCLM.contDiff.contDiffAt.comp x hUnit
    have hIm := Complex.imCLM.contDiff.contDiffAt.comp x hUnit
    exact (hDiff.mul ((hRe.mul hRe).add (hIm.mul hIm))).congr_of_eventuallyEq (by
      filter_upwards [T.open_source.eventually_mem hT] with y hy
      have he := reframedLineDensity_eq hs hcocycle n i j ((c (C := C) i).symm y) ((c (C := C) i).map_target hy.1) hy.2
      rwa [(c (C := C) i).right_inv hy.1] at he)
  positive i x hx := by
    let p := (c (C := C) i).symm x
    let j := s p
    have hj := hs p
    have hMem : x ∈ ((c (C := C) i).symm.trans (d (C := C) j)).source := ⟨hx, hj⟩
    exact mul_pos (n.positive j _ ((d (C := C) j).map_source hj)) (Complex.normSq_pos.mpr (hG _ _ x hMem).2)
  transition i i' p hi hi' := by
    let j := s p
    have hj := hs p
    change reframedLineDensity (s := s) n i (c (C := C) i p) =
      reframedLineDensity (s := s) n i' (c (C := C) i' p) * Complex.normSq (g (.inl i) (.inl i') (c (C := C) i p))
    rw [reframedLineDensity_eq hs hcocycle n i j p hi hj, reframedLineDensity_eq hs hcocycle n i' j p hi' hj,
      hcocycle (.inl i) (.inl i') (.inr j) p hi hi' hj, map_mul, mul_assoc]

/-- The reframed metric and the original metric have the prescribed mixed transition. -/
theorem ChartHermitianLineMetric.reframeAtlas_density (i : I) (j : J) (p : M)
    (hi : p ∈ (c (C := C) i).source) (hj : p ∈ (d (C := C) j).source) :
    (n.reframeAtlas hs hG hcocycle hCD).density i (c (C := C) i p) =
      n.density j (d (C := C) j p) * Complex.normSq (g (.inl i) (.inr j) (c (C := C) i p)) :=
  reframedLineDensity_eq hs hcocycle n i j p hi hj

end

end Uniruledness.AbelianCover
