import Uniruledness.AbelianCover.MorseSurgeryTransition
import Uniruledness.AbelianCover.SimultaneousMorseCollarTransition

/-! Simultaneous Morse surgery data for disjoint charts at a common
critical height. -/

namespace Uniruledness.AbelianCover

open Function Metric Set
open scoped ContDiff Manifold

noncomputable section

variable {ι I M E V : Type*} [Finite ι] [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type*) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Model (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev LevelModel (d : ℕ) := Model (Fin d → ℝ)

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Disjoint attaching tubes and cap pieces at one critical height
are connected by a common exterior diffeomorphism. In each overlap
this map is exactly the exchange of the sphere and disk factors. -/
theorem exists_simultaneous_morseSurgeryTransition (f : M → ℝ)
    (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f) {c t : ℝ} {d : ℕ}
    (A : RegularLevelAtlas (I := I) f (c - t) d) (B : RegularLevelAtlas (I := I) f (c + t) d)
    (e : ι → OpenPartialHomeomorph M (E × V))
    (hDisj : Pairwise fun i j => Disjoint (e i).source (e j).source)
    (he : ∀ i, ContMDiffOn (Model (I → ℝ)) (Model (E × V)) ∞ (e i) (e i).source)
    (hei : ∀ i, ContMDiffOn (Model (E × V)) (Model (I → ℝ)) ∞ (e i).symm (e i).target)
    (hHeight : ∀ i, ∀ x ∈ (e i).source, f x = c + quadraticMorseFunction (e i x))
    {l u r₀ r₁ r₂ r₃ εInner εOuter Rmax : ℝ}
    (ha : c - t ∈ Ioo l u) (hb : c + t ∈ Ioo l u)
    (ht : 0 < t) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (h12 : r₁ < r₂) (h23 : r₂ < r₃) (hεInner : 0 < εInner) (hεOuter : 0 < εOuter)
    (hBand : morseSurgeryRadius t r₂ < morseSurgeryRadius t r₁ + εOuter)
    (hR : morseSurgeryRadius t r₁ + εOuter < Rmax)
    (hOuter : morseSurgeryRadius t r₃ ≤ Rmax) (hMax : Rmax < r₀ ^ 2)
    (hChart : ∀ i, ball (0 : E × V) r₀ ⊆ (e i).target)
    (hSafe : ∀ h ∈ Icc l u, |h - c| < morseSurgeryRadius t r₁ - εInner)
    (hComp : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → (∀ i, x ≠ (e i).symm 0) →
      mfderiv (Model (I → ℝ)) (Model ℝ) f x ≠ 0)
    (p₀ : Sphere E) (q₀ : Sphere V) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    ∃ ρ : M → ℝ, ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ ρ ∧
      ∃ (T : ι → OpenPartialHomeomorph (Sphere E × V) {x // f x = c - t})
        (H : ι → OpenPartialHomeomorph (E × Sphere V) {x // f x = c + t}),
        Pairwise (fun i j => Disjoint (T i).target (T j).target) ∧
        Pairwise (fun i j => Disjoint (H i).target (H j).target) ∧
        (∀ x : {x // f x = c + t}, ρ x.val ≤ morseSurgeryRadius t r₁ → ∃ i, x ∈ (H i).target) ∧
        {x : {x // f x = c - t} | ρ x.val ≤ morseSurgeryRadius t r₁} =
          ⋃ i, T i '' (univ ×ˢ closedBall (0 : V) r₁) ∧
        (∀ i, (T i).source = univ ×ˢ ball (0 : V) r₃ ∧
          (T i).target = {x | x.val ∈ (e i).source ∧ ρ x.val < morseSurgeryRadius t r₃} ∧
          (H i).source = ball (0 : E) r₂ ×ˢ univ ∧
          (H i).target = {x | x.val ∈ (e i).source ∧ ρ x.val < morseSurgeryRadius t r₂} ∧
          ContMDiffOn ((𝓡 m).prod (Model V)) (LevelModel d) ∞ (T i) (T i).source ∧
          ContMDiffOn (LevelModel d) ((𝓡 m).prod (Model V)) ∞ (T i).symm (T i).target ∧
          ContMDiffOn ((Model E).prod (𝓡 n)) (LevelModel d) ∞ (H i) (H i).source ∧
          ContMDiffOn (LevelModel d) ((Model E).prod (𝓡 n)) ∞ (H i).symm (H i).target ∧
          (∀ z ∈ (T i).source, ρ (T i z).val = morseSurgeryRadius t ‖z.2‖) ∧
          (∀ z ∈ (H i).source, ρ (H i z).val = morseSurgeryRadius t ‖z.1‖) ∧
          (∀ z ∈ (T i).source, (T i z).val = (e i).symm (negativeQuadraticMorseLevel t ht z).val) ∧
          (∀ z ∈ (H i).source, (H i z).val = (e i).symm (positiveQuadraticMorseLevel t ht z).val)) ∧
        ∃ D : M ≃ₘ^∞⟮Model (I → ℝ), Model (I → ℝ)⟯ M,
          (∀ x, f x = c - t ∧ morseSurgeryRadius t r₁ < ρ x ↔
            f (D x) = c + t ∧ morseSurgeryRadius t r₁ < ρ (D x)) ∧
          ∀ i, ∀ r ∈ Ioo r₁ r₂, ∀ (p : Sphere E) (q : Sphere V),
            D (T i (p, r • (q : V))).val = (H i (r • (p : E), q)).val := by
  let := A.chartedSpace
  let := B.chartedSpace
  have hr₂ := hr₁.trans h12
  have hr₃ := hr₂.trans h23
  have hMono := morseSurgeryRadius_strictMonoOn t
  have hR₂ : morseSurgeryRadius t r₂ ≤ Rmax := (hBand.trans hR).le
  obtain ⟨ρ, hρ, hExact, hInside, D, hExterior, hCollar⟩ :=
    exists_simultaneous_morseCollar_ambientDiffeomorph f hf e hDisj he hei hHeight ha hb hr₀
      hεInner hεOuter hR hMax hChart hSafe hComp hRegular
  choose σ _ hExact₀ hInside₀ using fun i =>
    exists_smoothMorseRadiusCutoff (e i) (he i) hr₀ hMax (hChart i)
  have hFrom (i : ι) (x : M) (hx : σ i x < Rmax) :
      x ∈ (e i).source ∧ ρ x = σ i x := by
    obtain ⟨hX, hRad⟩ := hInside₀ i x hx
    exact ⟨hX, (hExact i x hX (hRad ▸ hx.le)).trans hRad.symm⟩
  have hTo (i : ι) (x : M) (hx : x ∈ (e i).source) (h : ρ x < Rmax) : σ i x = ρ x := by
    obtain ⟨j, hxJ, hRad⟩ := hInside x h
    have heq : j = i := by
      by_contra hn
      exact Set.disjoint_left.mp (hDisj hn) hxJ hx
    subst j
    exact (hExact₀ i x hx (hRad ▸ h.le)).trans hRad.symm
  choose T hTS hTT₀ hT hTi hTE using fun i =>
    exists_negativeMorseLevelPiece (m := m) A (e i) (he i) (hei i) (hHeight i) (σ i)
      ht hr₀ hr₃ hMax hOuter (hChart i) (hExact₀ i) (hInside₀ i) p₀
  choose H hHS hHT₀ hH hHi hHE using fun i =>
    exists_positiveMorseLevelPiece (n := n) B (e i) (he i) (hei i) (hHeight i) (σ i)
      ht hr₀ hr₂ hMax hR₂ (hChart i) (hExact₀ i) (hInside₀ i) q₀
  have hCut (i : ι) {s : ℝ} (hs : s ≤ Rmax) (x : M) :
      σ i x < s ↔ x ∈ (e i).source ∧ ρ x < s := by
    constructor
    · intro h
      obtain ⟨hX, hEq⟩ := hFrom i x (h.trans_le hs)
      exact ⟨hX, hEq.symm ▸ h⟩
    · intro h
      exact (hTo i x h.1 (h.2.trans_le hs)).symm ▸ h.2
  have hTT (i : ι) : (T i).target = {x | x.val ∈ (e i).source ∧ ρ x.val < morseSurgeryRadius t r₃} := by
    rw [hTT₀ i]
    exact Set.ext (fun x => hCut i hOuter x.val)
  have hHT (i : ι) : (H i).target = {x | x.val ∈ (e i).source ∧ ρ x.val < morseSurgeryRadius t r₂} := by
    rw [hHT₀ i]
    exact Set.ext (fun x => hCut i hR₂ x.val)
  have hTD : Pairwise fun i j => Disjoint (T i).target (T j).target := by
    intro i j hij
    rw [hTT i, hTT j]
    exact ((hDisj hij).preimage Subtype.val).mono (fun _ h => h.1) (fun _ h => h.1)
  have hHD : Pairwise fun i j => Disjoint (H i).target (H j).target := by
    intro i j hij
    rw [hHT i, hHT j]
    exact ((hDisj hij).preimage Subtype.val).mono (fun _ h => h.1) (fun _ h => h.1)
  have hRadT (i : ι) (z : Sphere E × V) (hz : z ∈ (T i).source) :
      ρ (T i z).val = morseSurgeryRadius t ‖z.2‖ := by
    have hX := (T i).map_source hz
    rw [hTT i] at hX
    have hzNorm : ‖z.2‖ < r₃ := by
      rw [hTS i] at hz
      exact mem_ball_zero_iff.mp hz.2
    have hRZ : quadraticMorseSquaredRadius (negativeQuadraticMorseLevel t ht z).val ≤ Rmax :=
      (negativeQuadraticMorseLevel_radius t ht z).trans_le
        ((hMono (norm_nonneg _) hr₃.le hzNorm).le.trans hOuter)
    have hZ := hChart i (quadraticMorseClosedRadius_subset_ball hr₀ hMax hRZ)
    have hCoord : e i (T i z).val = (negativeQuadraticMorseLevel t ht z).val := by
      rw [hTE i z hz, (e i).right_inv hZ]
    rw [hExact i _ hX.1 (hCoord.symm ▸ hRZ), hCoord]
    exact negativeQuadraticMorseLevel_radius t ht z
  have hRadH (i : ι) (z : E × Sphere V) (hz : z ∈ (H i).source) :
      ρ (H i z).val = morseSurgeryRadius t ‖z.1‖ := by
    have hX := (H i).map_source hz
    rw [hHT i] at hX
    have hzNorm : ‖z.1‖ < r₂ := by
      rw [hHS i] at hz
      exact mem_ball_zero_iff.mp hz.1
    have hRZ : quadraticMorseSquaredRadius (positiveQuadraticMorseLevel t ht z).val ≤ Rmax :=
      (positiveQuadraticMorseLevel_radius t ht z).trans_le
        ((hMono (norm_nonneg _) hr₂.le hzNorm).le.trans hR₂)
    have hZ := hChart i (quadraticMorseClosedRadius_subset_ball hr₀ hMax hRZ)
    have hCoord : e i (H i z).val = (positiveQuadraticMorseLevel t ht z).val := by
      rw [hHE i z hz, (e i).right_inv hZ]
    rw [hExact i _ hX.1 (hCoord.symm ▸ hRZ), hCoord]
    exact positiveQuadraticMorseLevel_radius t ht z
  have hCover (x : {x // f x = c + t}) (hx : ρ x.val ≤ morseSurgeryRadius t r₁) :
      ∃ i, x ∈ (H i).target := by
    have hBound := hx.trans_lt (hMono hr₁.le hr₂.le h12)
    obtain ⟨i, hXi, _⟩ := hInside x.val (hBound.trans_le hR₂)
    exact ⟨i, (hHT i).symm ▸ ⟨hXi, hBound⟩⟩
  have hClosed : {x : {x // f x = c - t} | ρ x.val ≤ morseSurgeryRadius t r₁} =
      ⋃ i, T i '' (univ ×ˢ closedBall (0 : V) r₁) := by
    ext x
    constructor
    · intro hx
      change ρ x.val ≤ morseSurgeryRadius t r₁ at hx
      have hBound := hx.trans_lt (hMono hr₁.le hr₃.le (h12.trans h23))
      obtain ⟨i, hi, _⟩ := hInside x.val (hBound.trans_le hOuter)
      have hXT : x ∈ (T i).target := (hTT i).symm ▸ ⟨hi, hBound⟩
      let z := (T i).symm x
      have hz : z ∈ (T i).source := (T i).map_target hXT
      have hxz : T i z = x := (T i).right_inv hXT
      have hRad := hRadT i z hz
      rw [hxz] at hRad
      have hz₁ : ‖z.2‖ ≤ r₁ := (hMono.le_iff_le (norm_nonneg _) hr₁.le).mp (hRad ▸ hx)
      exact mem_iUnion.mpr ⟨i, z, ⟨mem_univ _, mem_closedBall_zero_iff.mpr hz₁⟩, hxz⟩
    · intro hx
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hx
      have hz₁ : ‖z.2‖ ≤ r₁ := mem_closedBall_zero_iff.mp hz.2
      have hZ : z ∈ (T i).source :=
        (hTS i).symm ▸ ⟨hz.1, mem_ball_zero_iff.mpr (hz₁.trans_lt (h12.trans h23))⟩
      change ρ (T i z).val ≤ morseSurgeryRadius t r₁
      rw [hRadT i z hZ]
      exact hMono.monotoneOn (norm_nonneg _) hr₁.le hz₁
  refine ⟨ρ, hρ, T, H, hTD, hHD, hCover, hClosed,
    fun i => ⟨hTS i, hTT i, hHS i, hHT i, hT i, hTi i, hH i, hHi i,
      hRadT i, hRadH i, hTE i, hHE i⟩, D, hExterior, ?_⟩
  intro i r hr p q
  have hr' := hr₁.trans hr.1
  have hQ : ‖r • (q : V)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr', mem_sphere_zero_iff_norm.mp q.2, mul_one]
  have hP : ‖r • (p : E)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr', mem_sphere_zero_iff_norm.mp p.2, mul_one]
  have hTz : (p, r • (q : V)) ∈ (T i).source := by
    rw [hTS i]
    exact ⟨mem_univ _, mem_ball_zero_iff.mpr (hQ.trans_lt (hr.2.trans h23))⟩
  have hHz : (r • (p : E), q) ∈ (H i).source := by
    rw [hHS i]
    exact ⟨mem_ball_zero_iff.mpr (hP.trans_lt hr.2), mem_univ _⟩
  have hRIn : morseSurgeryRadius t r ∈ Ioo (morseSurgeryRadius t r₁ - εInner) (morseSurgeryRadius t r₁ + εOuter) :=
    ⟨(sub_lt_self _ hεInner).trans (hMono hr₁.le hr'.le hr.1),
      (hMono hr'.le hr₂.le hr.2).trans hBand⟩
  have hMatch := hCollar i (morseSurgeryRadius t r) hRIn p q
  rw [show c - t - c = -t by ring, show c + t - c = t by ring] at hMatch
  rw [hTE i _ hTz, hHE i _ hHz, ← quadraticMorseCollarPath_negative ht hr',
    ← quadraticMorseCollarPath_positive ht hr']
  exact hMatch

end

end Uniruledness.AbelianCover
