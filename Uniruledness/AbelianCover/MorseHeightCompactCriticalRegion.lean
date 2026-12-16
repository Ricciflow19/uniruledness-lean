import Uniruledness.AbelianCover.MorseRelativeCompactHeight

/-! A height whose critical points are confined to a compact
interior region admits a relative Morse perturbation with distinct
critical values on the entire manifold. -/

namespace Uniruledness.AbelianCover

open Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V (d : ℕ) := Fin d → ℝ
private abbrev J (d : ℕ) := 𝓘(ℝ, V d)
private abbrev R := 𝓘(ℝ, ℝ)

private theorem exists_compact_neighborhood_inside_open {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] {K G : Set X} (hK : IsCompact K) (hG : IsOpen G) (hKG : K ⊆ G) :
    ∃ L : Set X, IsCompact L ∧ K ⊆ interior L ∧ L ⊆ G := by
  have hN (x : K) : ∃ U : Set X, IsCompact U ∧ x.val ∈ interior U ∧ U ⊆ G :=
    exists_compact_subset hG (hKG x.property)
  choose U hU hiU hUG using hN
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => interior (U x)) (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hiU ⟨x, hx⟩⟩)
  let L := ⋃ i ∈ s, U i
  refine ⟨L, s.isCompact_biUnion (fun i _ => hU i), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
    exact interior_mono (fun _ hy => mem_iUnion₂.mpr ⟨i, hi, hy⟩) hxi
  · intro x hx
    obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp hx
    exact hUG i hxi

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (V (d + 1)) M]
  [IsManifold (J (d + 1)) ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

set_option maxHeartbeats 4500000 in
/-- If the initial height is regular outside a compact subset of
the perturbation region, a perturbation supported in that region
has only nondegenerate critical points and distinct critical values
everywhere. The final critical set is still finite. -/
theorem exists_relative_morse_height_of_compact_critical_region
    {f : M → ℝ} (hf : ContMDiff (J (d + 1)) R ∞ f)
    {K G : Set M} (hK : IsCompact K) (hG : IsOpen G) (hKG : K ⊆ G)
    (hRegular : ∀ x ∉ K, mfderiv (J (d + 1)) R f x ≠ 0) :
    ∃ g : M → ℝ, ContMDiff (J (d + 1)) R ∞ g ∧ EqOn g f Gᶜ ∧
      {x | mfderiv (J (d + 1)) R g x = 0}.Finite ∧
      InjOn g {x | mfderiv (J (d + 1)) R g x = 0} ∧
      ∀ x, mfderiv (J (d + 1)) R g x = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin (d + 1)) g x) 0).det := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (V (d + 1)) M
  obtain ⟨L, hL, hKL, hLG⟩ := exists_compact_neighborhood_inside_open hK hG hKG
  obtain ⟨Q, hQ, hLQ, hQG⟩ := exists_compact_neighborhood_inside_open hL hG hLG
  let S := Q \ interior L
  have hS : IsCompact S := hQ.diff isOpen_interior
  obtain ⟨h, hh, hEq, hReg, hMorse⟩ :=
    exists_smooth_morse_perturbation_preserving_compact_regular hf hL hS isOpen_interior hLQ
      (fun x hx => hRegular x (fun hx' => hx.2 (hKL hx')))
  have hOutside (b : M → ℝ) (hb : ContMDiff (J (d + 1)) R ∞ b) (hbf : EqOn b f (interior Q)ᶜ)
      (x : M) (hx : x ∉ Q) : mfderiv (J (d + 1)) R b x ≠ 0 := by
    have hGerm : b =ᶠ[𝓝 x] fun y => f y + 0 :=
      (hQ.isClosed.isOpen_compl.eventually_mem hx).mono (fun y hy =>
        (hbf (fun hz => hy (interior_subset hz))).trans (add_zero _).symm)
    exact fun hc => hRegular x (fun hk => hx (interior_subset (hLQ (interior_subset (hKL hk)))))
      ((critical_iff_of_germ_add_const hGerm hf hb).mp hc)
  have hInterior (x : M) (hx : x ∈ Q) (hc : mfderiv (J (d + 1)) R h x = 0) :
      x ∈ interior L := by
    by_contra hNeg
    exact hReg x ⟨hx, hNeg⟩ hc
  have hHess (x : M) (hx : x ∈ Q) (hc : mfderiv (J (d + 1)) R h x = 0) :
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin (d + 1)) h x) 0).det := by
    obtain ⟨p, hp, hcp⟩ := hMorse x (interior_subset (hInterior x hx hc))
    have hPref := (chartCriticalPointsNondegenerate_at_singleton_iff hh hp (mem_chart_source _ _)).mp hcp
    exact isUnit_centeredMorseHessian_of_preferred_chart hh x hc hPref
  have hFinite := finite_nondegenerate_critical_points_on_compact hh hQ rfl hHess
  obtain ⟨g, hg, hEq', hCrit, hDistinct, hHess'⟩ :=
    exists_distinct_critical_values_on_compact_subset hh hQ isOpen_interior hFinite
      (fun _ hx => hLQ (interior_subset (hInterior _ hx.1 hx.2)))
  have hFixed : EqOn g f (interior Q)ᶜ := hEq'.trans hEq
  have hInside (x : M) (hx : mfderiv (J (d + 1)) R g x = 0) : x ∈ Q := by
    by_contra h
    exact hOutside g hg hFixed x h hx
  have hKcrit : {x | mfderiv (J (d + 1)) R g x = 0} ⊆ {x ∈ Q | mfderiv (J (d + 1)) R g x = 0} :=
    fun x hx => ⟨hInside x hx, hx⟩
  have hFinG : {x ∈ Q | mfderiv (J (d + 1)) R g x = 0}.Finite := by
    rw [hCrit]
    exact hFinite
  refine ⟨g, hg, hFixed.mono (compl_subset_compl.mpr (interior_subset.trans hQG)),
    hFinG.subset hKcrit, hDistinct.mono hKcrit, ?_⟩
  · intro x hx
    have hQx := hInside x hx
    have hhx : x ∈ {y ∈ Q | mfderiv (J (d + 1)) R h y = 0} := hCrit ▸
      (show x ∈ {y ∈ Q | mfderiv (J (d + 1)) R g y = 0} from ⟨hQx, hx⟩)
    rw [hHess' x hQx hx]
    exact hHess x hQx hhx.2

end

end Uniruledness.AbelianCover
