import Uniruledness.AbelianCover.ExtendedMorseTubeCancellationByCriticalGap
import Uniruledness.AbelianCover.LoweringExtendedMorseHeight
import Uniruledness.AbelianCover.ProperMorseExtendedConnectingTubes

/-! No height-gap bound is needed when one transverse block
is absent. A one-sided change preserves the sign of the
remaining definite quadratic block. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E V M : Type} {D : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold 𝓘(ℝ, D) ∞ M] [T2Space M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ
private abbrev J := Model (ℝ × (E × V))

set_option maxHeartbeats 4700000 in
/-- The minimum and index-one pair, or the top two indices
dually, can be cancelled in a uniform-width extended tube
of any positive radius. -/
theorem exists_cancel_definite_extended_morse_tube
    (hDefinite : Subsingleton E ∨ Subsingleton V)
    (f : M → ℝ) (hf : ContMDiff (Model D) R ∞ f) (p q : M) (hpq : f p < f q)
    (T : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hT : ContMDiffOn (J (E := E) (V := V)) (Model D) ∞ T T.source)
    (hTi : ContMDiffOn (Model D) (J (E := E) (V := V)) ∞ T.symm T.target)
    {l u ρ : ℝ} (hl : l < 0) (hu : 1 < u) (hρ : 0 < ρ)
    (hDomain : Icc l u ×ˢ ball (0 : E × V) ρ ⊆ T.source)
    (hp : T (0, 0) = p) (hq : T (1, 0) = q)
    (hCrit : {y ∈ T.target | mfderiv (Model D) R f y = 0} = {p, q}) :
    let H := extendedConnectingOrbitHeight (f p) (f q) 1
    f q < H l → H u < f p → (∀ z ∈ T.source, f (T z) = H z.1 + quadraticMorseFunction z.2) →
    ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧
      (∃ K ⊆ T.target, IsCompact K ∧ EqOn g f Kᶜ) ∧
      {x | mfderiv (Model D) R g x = 0} = {x | mfderiv (Model D) R f x = 0} \ {p, q} := by
  dsimp only
  intro hL hU hProfile
  let H := extendedConnectingOrbitHeight (f p) (f q) 1
  let r := ρ ^ 2 / 2
  have hr : 0 < r := half_pos (sq_pos_of_pos hρ)
  have hDisk := morse_transverse_disk_subset_product_ball (E := E) (V := V) hρ
    (show r < ρ ^ 2 from half_lt_self (sq_pos_of_pos hρ))
  let A := Icc l u ×ˢ {w : E × V | morseTransverseRadiusSq w ≤ r}
  have hSub : A ⊆ T.source := (prod_mono Subset.rfl hDisk).trans hDomain
  let χ (s : ℝ) := 1 - Real.smoothTransition (s / r)
  have hχ : ContDiff ℝ ∞ χ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.div_const _))
  have hχ₀ : χ 0 = 1 := by simp [χ]
  have hχSupp (s : ℝ) (hs : r < s) : χ s = 0 := by
    have he := Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).2 (by simpa using hs.le))
    simp [χ, he]
  have hχAnti : Antitone χ := fun _ _ h =>
    sub_le_sub_left (Real.smoothTransition.monotone (div_le_div_of_nonneg_right h hr.le)) _
  let K := T '' A
  have hKT : K ⊆ T.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact T.map_source (hSub hz)
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_morse_transverse_disk r)).image_of_continuousOn
      (T.continuousOn.mono hSub)
  have hRad₀ : morseTransverseRadiusSq (0 : E × V) ≤ r := by
    simpa [morseTransverseRadiusSq] using hr.le
  have hpK : p ∈ K := ⟨(0, 0), ⟨⟨hl.le, zero_le_one.trans hu.le⟩, hRad₀⟩, hp⟩
  have hqK : q ∈ K := ⟨(1, 0), ⟨⟨hl.le.trans zero_le_one, hu.le⟩, hRad₀⟩, hq⟩
  have hRemove (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (hβSupp : ∀ t ∉ Icc l u, β t = 0)
      (hβDer : ∀ t ∈ Icc l u, deriv H t + deriv β t < 0)
      (hNegative : ∀ t ∈ Icc l u, ∀ w : E × V, w.1 ≠ 0 → β t * deriv χ (morseTransverseRadiusSq w) ≠ 1)
      (hPositive : ∀ t ∈ Icc l u, ∀ w : E × V, w.2 ≠ 0 → β t * deriv χ (morseTransverseRadiusSq w) ≠ -1) :
      ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧ EqOn g f Kᶜ ∧
        {x | mfderiv (Model D) R g x = 0} = {x | mfderiv (Model D) R f x = 0} \ K :=
    exists_remove_critical_points_in_separable_height_tube_of_coefficients hf T hT hTi hSub
      H β χ (contDiff_extendedConnectingOrbitHeight hpq.le 1) hβ hχ hProfile hβSupp hχSupp hχ₀
      (fun t ht w _ => hNegative t ht w) (fun t ht w _ => hPositive t ht w) (fun t ht => (hβDer t ht).ne)
  have hLocal : ∃ g : M → ℝ, ContMDiff (Model D) R ∞ g ∧ EqOn g f Kᶜ ∧
      {x | mfderiv (Model D) R g x = 0} = {x | mfderiv (Model D) R f x = 0} \ K := by
    rcases hDefinite with hE | hV
    · obtain ⟨β, hβ, hβSupp, hβNeg, hβDer⟩ :=
        exists_smooth_lowering_of_extended_morse_height hpq zero_le_one hl hu hU
      refine hRemove β hβ hβSupp hβDer (fun _ _ _ hn => (hn (hE.elim _ _)).elim) ?_
      intro t _ w _
      exact ne_of_gt (lt_of_lt_of_le (by norm_num) (mul_nonneg_of_nonpos_of_nonpos
        (hβNeg t) (hχAnti.deriv_nonpos (x := morseTransverseRadiusSq w))))
    · obtain ⟨β, hβ, hβSupp, hβPos, hβDer⟩ :=
        exists_smooth_raising_of_extended_morse_height hpq zero_le_one hl hu hL
      refine hRemove β hβ hβSupp hβDer ?_ (fun _ _ _ hn => (hn (hV.elim _ _)).elim)
      intro t _ w _
      exact ne_of_lt (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos
        (hβPos t) (hχAnti.deriv_nonpos (x := morseTransverseRadiusSq w))) zero_lt_one)
  obtain ⟨g, hg, hFixed, hRemoved⟩ := hLocal
  refine ⟨g, hg, ⟨K, hKT, hK, hFixed⟩, hRemoved.trans ?_⟩
  ext x
  change (mfderiv (Model D) R f x = 0 ∧ x ∉ K) ↔
    (mfderiv (Model D) R f x = 0 ∧ x ∉ ({p, q} : Set M))
  have hPQ : ({p, q} : Set M) ⊆ K := by
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | hq'
    · exact hpK
    · exact (mem_singleton_iff.mp hq').symm ▸ hqK
  exact ⟨fun ⟨hx, hKx⟩ => ⟨hx, fun hy => hKx (hPQ hy)⟩,
    fun ⟨hx, hpqx⟩ => ⟨hx, fun hy => hpqx (hCrit ▸ (show x ∈ {y ∈ T.target | mfderiv (Model D) R f y = 0}
      from ⟨hKT hy, hx⟩))⟩⟩

/-- A definite-index unique connection in the actual proper
Morse flow can be cancelled once its extended tube is built.
The lower point has index zero or the upper point is a maximum. -/
theorem HasExtendedSeparableMorseOrbitTube.cancel_definite
    {I N : Type} [Fintype I] [DecidableEq I]
    [TopologicalSpace N] [ChartedSpace (I → ℝ) N] [IsManifold 𝓘(ℝ, I → ℝ) ∞ N]
    [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
    {f : N → ℝ} {Φ : N × ℝ → N} {x p q : N}
    (hTube : HasExtendedSeparableMorseOrbitTube (I := I) E V f Φ x p q)
    (hf : ContMDiff (Model (I → ℝ)) R ∞ f) (hpq : f p < f q)
    (hIndex : Module.finrank ℝ E = 0 ∨ Module.finrank ℝ V = 1) :
    ∃ g : N → ℝ, ContMDiff (Model (I → ℝ)) R ∞ g ∧
      (∃ K : Set N, IsCompact K ∧ EqOn g f Kᶜ) ∧
      {y | mfderiv (Model (I → ℝ)) R g y = 0} =
        {y | mfderiv (Model (I → ℝ)) R f y = 0} \ {p, q} := by
  obtain ⟨v, hv, l, u, ρ, U, T, hl, hu, hρ, _, hU, hSrc, hT, hTi, hp, hq, _, hProfile, hL, hR, _, _, hCrit⟩ :=
    hTube
  have hDomain : Icc l u ×ˢ ball (0 : E × OrthogonalTo v) ρ ⊆ T.source :=
    hSrc.symm ▸ prod_mono hU Subset.rfl
  have hDefinite : Subsingleton E ∨ Subsingleton (OrthogonalTo v) := by
    rcases hIndex with hE | hV
    · exact Or.inl (Module.finrank_zero_iff.mp hE)
    · have hv₀ : v ≠ 0 := by
        intro he
        simp [he] at hv
      letI : Fact (Module.finrank ℝ V = 0 + 1) := ⟨by simpa using hV⟩
      exact Or.inr (Module.finrank_zero_iff.mp (Submodule.finrank_orthogonal_span_singleton hv₀))
  obtain ⟨g, hg, ⟨K, _, hK, hEq⟩, hRemoved⟩ :=
    exists_cancel_definite_extended_morse_tube hDefinite f hf p q hpq T hT hTi hl hu hρ
      hDomain hp hq hCrit hL hR hProfile
  exact ⟨g, hg, ⟨K, hK, hEq⟩, hRemoved⟩

end

end Uniruledness.AbelianCover
