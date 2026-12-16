import Uniruledness.AbelianCover.MorseSurgeryTransition

/-! Disjoint Morse charts centered at the same height yield disjoint
lower attaching tubes and upper cap pieces on the same two levels. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {ι I M E V : Type} [Finite ι] [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m n : ℕ} [Fact (finrank ℝ E = m + 1)] [Fact (finrank ℝ V = n + 1)]

private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev Sphere (F : Type) [NormedAddCommGroup F] := sphere (0 : F) 1

set_option maxHeartbeats 8500000 in
/-- A finite family of disjoint Morse charts for one critical height
has a uniform choice of small level distance and radius. Each lower
tube and upper cap is expressed in its original Morse coordinates. -/
theorem exists_simultaneous_morse_level_pieces
    (f : M → ℝ) (c : ℝ) (e : ι → OpenPartialHomeomorph M (E × V))
    (hDisj : Pairwise fun i j => Disjoint (e i).source (e j).source)
    (hZero : ∀ i, (0 : E × V) ∈ (e i).target)
    (he : ∀ i, ContMDiffOn (J (I → ℝ)) (J (E × V)) ∞ (e i) (e i).source)
    (hei : ∀ i, ContMDiffOn (J (E × V)) (J (I → ℝ)) ∞ (e i).symm (e i).target)
    (hHeight : ∀ i, ∀ x ∈ (e i).source, f x = c + quadraticMorseFunction (e i x))
    (p₀ : Sphere E) (q₀ : Sphere V) :
    ∃ ε > 0, ∀ {t : ℝ} (ht : 0 < t) (_ : t < ε) {d : ℕ}
      (A : RegularLevelAtlas (I := I) f (c - t) d) (B : RegularLevelAtlas (I := I) f (c + t) d),
      letI := A.chartedSpace
      letI := B.chartedSpace
      ∃ r > 0, ∃ (ρ : ι → M → ℝ)
        (T : ι → OpenPartialHomeomorph (Sphere E × V) {x // f x = c - t})
        (H : ι → OpenPartialHomeomorph (E × Sphere V) {x // f x = c + t}),
        Pairwise (fun i j => Disjoint (T i).target (T j).target) ∧
        Pairwise (fun i j => Disjoint (H i).target (H j).target) ∧
        ∀ i, ContMDiff (J (I → ℝ)) (J ℝ) ∞ (ρ i) ∧
          (T i).source = univ ×ˢ ball (0 : V) r ∧ (H i).source = ball (0 : E) r ×ˢ univ ∧
          (T i).target = {x | ρ i x.val < morseSurgeryRadius t r} ∧
          (H i).target = {x | ρ i x.val < morseSurgeryRadius t r} ∧
          ContMDiffOn ((𝓡 m).prod (J V)) (J (Fin d → ℝ)) ∞ (T i) (T i).source ∧
          ContMDiffOn (J (Fin d → ℝ)) ((𝓡 m).prod (J V)) ∞ (T i).symm (T i).target ∧
          ContMDiffOn ((J E).prod (𝓡 n)) (J (Fin d → ℝ)) ∞ (H i) (H i).source ∧
          ContMDiffOn (J (Fin d → ℝ)) ((J E).prod (𝓡 n)) ∞ (H i).symm (H i).target ∧
          (∀ z ∈ (T i).source, (T i z).val = (e i).symm (negativeQuadraticMorseLevel t ht z).val) ∧
          (∀ z ∈ (H i).source, (H i z).val = (e i).symm (positiveQuadraticMorseLevel t ht z).val) := by
  have hOpen : IsOpen (⋂ i, (e i).target) := isOpen_iInter_of_finite fun i => (e i).open_target
  obtain ⟨r₀, hr₀, hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds (mem_iInter.mpr hZero))
  have hChart (i : ι) : ball (0 : E × V) r₀ ⊆ (e i).target := fun z hz => mem_iInter.mp (hBall hz) i
  let Rmax := r₀ ^ 2 / 2
  let ε := Rmax / 2
  have hRpos : 0 < Rmax := by dsimp [Rmax]; positivity
  have hMax : Rmax < r₀ ^ 2 := by dsimp [Rmax]; nlinarith
  refine ⟨ε, half_pos hRpos, ?_⟩
  intro t ht htε d A B
  let := A.chartedSpace
  let := B.chartedSpace
  let r := Real.sqrt (Rmax / 4)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hRad : t + 2 * r ^ 2 ≤ Rmax := by
    change t < Rmax / 2 at htε
    rw [show r ^ 2 = Rmax / 4 from Real.sq_sqrt (by positivity)]
    linarith
  choose ρ hρ hExact hInside using fun i =>
    exists_smoothMorseRadiusCutoff (e i) (he i) hr₀ hMax (hChart i)
  choose T hTS hTT hT hTi hTVal using fun i =>
    exists_negativeMorseLevelPiece (m := m) A (e i) (he i) (hei i) (hHeight i) (ρ i)
      ht hr₀ hr hMax hRad (hChart i) (hExact i) (hInside i) p₀
  choose H hHS hHT hH hHi hHVal using fun i =>
    exists_positiveMorseLevelPiece (n := n) B (e i) (he i) (hei i) (hHeight i) (ρ i)
      ht hr₀ hr hMax hRad (hChart i) (hExact i) (hInside i) q₀
  have hTInside (i : ι) : (T i).target ⊆ Subtype.val ⁻¹' (e i).source := by
    intro x hx
    rw [hTT i] at hx
    exact (hInside i x.val (hx.trans_le hRad)).1
  have hHInside (i : ι) : (H i).target ⊆ Subtype.val ⁻¹' (e i).source := by
    intro x hx
    rw [hHT i] at hx
    exact (hInside i x.val (hx.trans_le hRad)).1
  refine ⟨r, hr, ρ, T, H, ?_, ?_, fun i => ⟨hρ i, hTS i, hHS i, hTT i, hHT i, hT i, hTi i,
    hH i, hHi i, hTVal i, hHVal i⟩⟩
  · intro i j hij
    exact ((hDisj hij).preimage Subtype.val).mono (hTInside i) (hTInside j)
  · intro i j hij
    exact ((hDisj hij).preimage Subtype.val).mono (hHInside i) (hHInside j)

end

end Uniruledness.AbelianCover
