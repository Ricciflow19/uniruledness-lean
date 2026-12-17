import Uniruledness.AbelianCover.MorseSurgeryTransition
import Uniruledness.AbelianCover.HandleBeltCrossingLoop
import Uniruledness.AbelianCover.EmbeddedReturnArcInBeltChart
import Uniruledness.AbelianCover.RealLinearManifoldModel

/-! The exterior identification in an index-one Morse
transition yields a loop through its belt sphere. -/

namespace Uniruledness.AbelianCover

open Metric Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

universe u

section SmoothTransition

variable {ι M E V : Type u} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [hE : Fact (Module.finrank ℝ E = 0 + 1)] [hV : Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type*) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Model (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

include hE hV in
set_option maxHeartbeats 1300000 in
/-- If the level below an index-one critical point is
path connected, the level above contains a loop crossing
the belt sphere once along a straight coordinate arc. -/
theorem exists_belt_crossing_loop_at_index_one_morse_transition_with_smooth_chart
    (f : M → ℝ)
    (hf : ContMDiff (Model (ι → ℝ)) (Model ℝ) ∞ f) {c t : ℝ} {d : ℕ}
    (A : RegularLevelAtlas («I» := ι) f (c - t) d) (B : RegularLevelAtlas («I» := ι) f (c + t) d)
    (e : OpenPartialHomeomorph M (E × V))
    (he : ContMDiffOn (Model (ι → ℝ)) (Model (E × V)) ∞ e e.source)
    (hei : ContMDiffOn (Model (E × V)) (Model (ι → ℝ)) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, f x = c + quadraticMorseFunction (e x))
    {l u r₀ r₁ r₂ r₃ Rmax : ℝ}
    (ha : c - t ∈ Ioo l u) (hb : c + t ∈ Ioo l u)
    (ht : 0 < t) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hOuter : morseSurgeryRadius t r₃ ≤ Rmax) (hMax : Rmax < r₀ ^ 2)
    (hChart : ball (0 : E × V) r₀ ⊆ e.target)
    (hComp : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → x ≠ e.symm 0 →
      mfderiv (Model (ι → ℝ)) (Model ℝ) f x ≠ 0)
    [PathConnectedSpace {x : M // f x = c - t}]
    (p : Sphere E) (q : Sphere V) (hDim : 1 < Module.finrank ℝ V) :
    letI := B.chartedSpace
    ∃ (H : OpenPartialHomeomorph (E × Sphere V) {x // f x = c + t}) (r : ℝ),
      r ∈ Ioo r₁ r₂ ∧ H.source = ball (0 : E) r₂ ×ˢ univ ∧
      (∀ z ∈ H.source, (H z).val = e.symm (positiveQuadraticMorseLevel t ht z).val) ∧
      ContMDiffOn ((Model E).prod (𝓡 n)) (Model (Fin d → ℝ)) ∞ H H.source ∧
      ContMDiffOn (Model (Fin d → ℝ)) ((Model E).prod (𝓡 n)) ∞ H.symm H.target ∧
      ∃ γ : Path (H (-r • p.val, q)) (H (-r • p.val, q)),
        (∀ s : unitInterval, s.val ≤ 1 / 2 → γ s = H ((r * (4 * s.val - 1)) • p.val, q)) ∧
        (∀ s : unitInterval, γ s ∈ range (fun v : Sphere V => H (0, v)) ↔ s.val = 1 / 4) := by
  obtain ⟨ρ, hρ, T, H, hTS, hTT, hHS, _, _, _, hH, hHi, hRadT, hRadH, _, hChartH,
    D, hExterior, hGlue⟩ := exists_morseSurgeryTransition_of_room (m := 0) (n := n) f hf A B
      e he hei hHeight ha hb ht hr₀ hr₁ h12 h23 hOuter hMax hChart hComp hRegular p q
  let X := {x : M // f x = c - t}
  let Y := {x : M // f x = c + t}
  let radius (x : M) := Real.sqrt ((ρ x - t) / 2)
  have hradius : Continuous radius := Real.continuous_sqrt.comp ((hρ.continuous.sub continuous_const).div_const _)
  let radiusLow (x : X) := radius x.val
  let radiusHigh (y : Y) := radius y.val
  have hSqrt (x : M) {s : ℝ} (hs : 0 ≤ s) (hx : ρ x = morseSurgeryRadius t s) : radius x = s := by
    change Real.sqrt ((ρ x - t) / 2) = s
    rw [hx, show (morseSurgeryRadius t s - t) / 2 = s ^ 2 by unfold morseSurgeryRadius; ring,
      Real.sqrt_sq hs]
  have hLess (x : M) {s : ℝ} (hs : 0 < s) : radius x < s ↔ ρ x < morseSurgeryRadius t s := by
    change Real.sqrt ((ρ x - t) / 2) < s ↔ ρ x < morseSurgeryRadius t s
    rw [Real.sqrt_lt' hs]
    unfold morseSurgeryRadius
    constructor <;> intro h <;> linarith
  have hGreater (x : M) {s : ℝ} (hs : 0 ≤ s) : s < radius x ↔ morseSurgeryRadius t s < ρ x := by
    change s < Real.sqrt ((ρ x - t) / 2) ↔ morseSurgeryRadius t s < ρ x
    rw [Real.lt_sqrt hs]
    unfold morseSurgeryRadius
    constructor <;> intro h <;> linarith
  have hTradius (v : Sphere E) (w : V) (hw : ‖w‖ < r₃) : radiusLow (T (v, w)) = ‖w‖ := by
    apply hSqrt _ (norm_nonneg _)
    apply hRadT
    rw [hTS]
    exact ⟨mem_univ _, mem_ball_zero_iff.mpr hw⟩
  have hTtarget : T.target = {x | radiusLow x < r₃} := by
    rw [hTT]
    exact Set.ext fun x => (hLess x.val (hr₁.trans (h12.trans h23))).symm
  have hBelt (v : Sphere V) : radiusHigh (H (0, v)) ≤ r₁ := by
    have hz : ((0 : E), v) ∈ H.source := by
      rw [hHS]
      exact ⟨mem_ball_zero_iff.mpr (by simpa using hr₁.trans h12), mem_univ _⟩
    have hZero := hSqrt _ (norm_nonneg (0 : E)) (hRadH _ hz)
    exact hZero.trans_le (by simpa using hr₁.le)
  let D' : C({x : X // r₁ < radiusLow x}, {y : Y // r₁ < radiusHigh y}) := by
    let d (x : {x : X // r₁ < radiusLow x}) := D x.val.val
    have hd : Continuous d := D.contMDiff.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)
    have hOut (x : {x : X // r₁ < radiusLow x}) :
        f (d x) = c + t ∧ morseSurgeryRadius t r₁ < ρ (d x) :=
      (hExterior x.val.val).mp ⟨x.val.property, (hGreater _ hr₁.le).mp x.property⟩
    exact ⟨fun x => ⟨⟨d x, (hOut x).1⟩, (hGreater _ hr₁.le).mpr (hOut x).2⟩,
      (hd.subtype_mk _).subtype_mk _⟩
  let r := (r₁ + r₂) / 2
  have hr : r ∈ Ioo r₁ r₂ := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hMatch (x : {x : X // r₁ < radiusLow x}) (v : Sphere E) (hx : x.val = T (v, r • q.val)) :
      (D' x).val = H (r • v.val, q) := by
    apply Subtype.ext
    change D x.val.val = (H (r • v.val, q)).val
    rw [hx]
    exact hGlue r hr v q
  obtain ⟨γ, hLin, hB⟩ := exists_handle_belt_crossing_loop T H hr₁ hr.1 (hr.2.trans h23) hr.2
    hTS hHS radiusLow (hradius.comp continuous_subtype_val) hTradius hTtarget radiusHigh hBelt D' p q hMatch hDim
  exact ⟨H, r, hr, hHS, hChartH, hH, hHi, γ, hLin, hB⟩

include hE hV in
set_option maxHeartbeats 1300000 in
/-- If the level below an index-one critical point is
path connected, the level above contains a loop crossing
the belt sphere once along a straight coordinate arc. -/
theorem exists_belt_crossing_loop_at_index_one_morse_transition
    (f : M → ℝ)
    (hf : ContMDiff (Model (ι → ℝ)) (Model ℝ) ∞ f) {c t : ℝ} {d : ℕ}
    (A : RegularLevelAtlas («I» := ι) f (c - t) d) (B : RegularLevelAtlas («I» := ι) f (c + t) d)
    (e : OpenPartialHomeomorph M (E × V))
    (he : ContMDiffOn (Model (ι → ℝ)) (Model (E × V)) ∞ e e.source)
    (hei : ContMDiffOn (Model (E × V)) (Model (ι → ℝ)) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, f x = c + quadraticMorseFunction (e x))
    {l u r₀ r₁ r₂ r₃ Rmax : ℝ}
    (ha : c - t ∈ Ioo l u) (hb : c + t ∈ Ioo l u)
    (ht : 0 < t) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hOuter : morseSurgeryRadius t r₃ ≤ Rmax) (hMax : Rmax < r₀ ^ 2)
    (hChart : ball (0 : E × V) r₀ ⊆ e.target)
    (hComp : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → x ≠ e.symm 0 →
      mfderiv (Model (ι → ℝ)) (Model ℝ) f x ≠ 0)
    [PathConnectedSpace {x : M // f x = c - t}]
    (p : Sphere E) (q : Sphere V) (hDim : 1 < Module.finrank ℝ V) :
    ∃ (H : OpenPartialHomeomorph (E × Sphere V) {x // f x = c + t}) (r : ℝ),
      r ∈ Ioo r₁ r₂ ∧ H.source = ball (0 : E) r₂ ×ˢ univ ∧
      (∀ z ∈ H.source, (H z).val = e.symm (positiveQuadraticMorseLevel t ht z).val) ∧
      ∃ γ : Path (H (-r • p.val, q)) (H (-r • p.val, q)),
        (∀ s : unitInterval, s.val ≤ 1 / 2 → γ s = H ((r * (4 * s.val - 1)) • p.val, q)) ∧
        ∀ s : unitInterval, γ s ∈ range (fun v : Sphere V => H (0, v)) ↔ s.val = 1 / 4 := by
  obtain ⟨H, r, hr, hSource, hChart', _, _, γ, hLine, hBelt⟩ :=
    exists_belt_crossing_loop_at_index_one_morse_transition_with_smooth_chart (n := n) f hf A B
      e he hei hHeight ha hb ht hr₀ hr₁ h12 h23 hOuter hMax hChart hComp hRegular p q hDim
  exact ⟨H, r, hr, hSource, hChart', γ, hLine, hBelt⟩

end SmoothTransition

section EmbeddedCircle

variable {ι M E V : Type}
  [Fintype ι] [DecidableEq ι] [TopologicalSpace M] [ChartedSpace (ι → ℝ) M]
  [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [eDim : Fact (Module.finrank ℝ E = 0 + 1)] [vDim : Fact (Module.finrank ℝ V = n + 1)]

include eDim vDim in
set_option maxHeartbeats 3500000 in
/-- If the level below an index-one critical point is
path connected, the level above contains a loop crossing
the belt sphere once along a straight coordinate arc. -/
theorem exists_smooth_belt_crossing_circle_at_index_one_morse_transition
    (f : M → ℝ)
    (hf : ContMDiff (Model (ι → ℝ)) (Model ℝ) ∞ f) {c t : ℝ} {d : ℕ}
    (A : RegularLevelAtlas («I» := ι) f (c - t) d) (B : RegularLevelAtlas («I» := ι) f (c + t) d)
    (e : OpenPartialHomeomorph M (E × V))
    (he : ContMDiffOn (Model (ι → ℝ)) (Model (E × V)) ∞ e e.source)
    (hei : ContMDiffOn (Model (E × V)) (Model (ι → ℝ)) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, f x = c + quadraticMorseFunction (e x))
    {l u r₀ r₁ r₂ r₃ Rmax : ℝ}
    (ha : c - t ∈ Ioo l u) (hb : c + t ∈ Ioo l u)
    (ht : 0 < t) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hOuter : morseSurgeryRadius t r₃ ≤ Rmax) (hMax : Rmax < r₀ ^ 2)
    (hChart : ball (0 : E × V) r₀ ⊆ e.target)
    (hComp : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → x ≠ e.symm 0 →
      mfderiv (Model (ι → ℝ)) (Model ℝ) f x ≠ 0)
    [PathConnectedSpace {x : M // f x = c - t}]
    (p : Sphere E) (q : Sphere V) (hDim : 1 < Module.finrank ℝ V) :
    ∃ (H : OpenPartialHomeomorph (E × Sphere V) {x // f x = c + t}) (r : ℝ),
      r ∈ Ioo r₁ r₂ ∧ H.source = ball (0 : E) r₂ ×ˢ univ ∧
      (∀ z ∈ H.source, (H z).val = e.symm (positiveQuadraticMorseLevel t ht z).val) ∧
      (letI := B.chartedSpace
       ContMDiffOn ((Model E).prod (𝓡 n)) (Model (Fin d → ℝ)) ∞ H H.source ∧
       ContMDiffOn (Model (Fin d → ℝ)) ((Model E).prod (𝓡 n)) ∞ H.symm H.target) ∧
      ∃ γ : Path (H (-r • p.val, q)) (H (-r • p.val, q)),
        (∀ s : unitInterval, s.val ≤ 1 / 2 → γ s = H ((r * (4 * s.val - 1)) • p.val, q)) ∧
        (∀ s : unitInterval, γ s ∈ range (fun v : Sphere V => H (0, v)) ↔ s.val = 1 / 4) ∧
        (2 < d → (∃ loop : C(AddCircle (1 : ℝ), {x : M // f x = c + t}), IsClosedEmbedding loop ∧
          (∀ s : unitInterval, s.val ≤ 1 / 2 →
            loop (unitIntervalCircle s) = H ((r * (2 * s.val - 1 / 2)) • p.val, q)) ∧
          ∀ s : unitInterval, loop (unitIntervalCircle s) ∈ range (fun v : Sphere V => H (0, v)) ↔
            s.val = 1 / 4) ∧
          (letI := B.chartedSpace
           HasSmoothCircleCrossingBelt (F := Fin d → ℝ)
             (fun u : ℝ => H (u • p.val, q)) (range (fun v : Sphere V => H (0, v))))) := by
  obtain ⟨H, r, hr, hHS, hChartH, hH, hHi, γ, hLin, hB⟩ :=
    exists_belt_crossing_loop_at_index_one_morse_transition_with_smooth_chart (n := n) f hf A B
      e he hei hHeight ha hb ht hr₀ hr₁ h12 h23 hOuter hMax hChart hComp hRegular p q hDim
  let Y := {x : M // f x = c + t}
  refine ⟨H, r, hr, hHS, hChartH, ⟨hH, hHi⟩, γ, hLin, hB, fun hd => ?_⟩
  let : ChartedSpace (Fin d → ℝ) Y := B.chartedSpace
  let : IsManifold (Model (Fin d → ℝ)) ∞ Y := B.isManifold
  let : Nonempty Y := ⟨H (r • p.val, q)⟩
  have hCY : IsCompact {x : M | f x = c + t} :=
    hComp.of_isClosed_subset (isClosed_singleton.preimage hf.continuous) (fun x hx => by
      change f x = c + t at hx
      change f x ∈ Icc l u
      rw [hx]
      exact Ioo_subset_Icc_self hb)
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hCY
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ (Fin d → ℝ)))
  let L : (Fin d → ℝ) ≃L[ℝ] F := toEuclidean
  let : ChartedSpace F Y := realLinearChartedSpace (M := Y) L
  let : IsManifold (Model F) ∞ Y := realLinearChartedSpace_isManifold (M := Y) L
  have hTo : ContMDiff (Model (Fin d → ℝ)) (Model F) ∞ (id : Y → Y) :=
    contMDiff_id_to_realLinearChartedSpace (M := Y) L
  have hFrom : ContMDiff (Model F) (Model (Fin d → ℝ)) ∞ (id : Y → Y) :=
    contMDiff_id_from_realLinearChartedSpace (M := Y) L
  have hH' : ContMDiffOn ((Model E).prod (𝓡 n)) (Model F) ∞ H H.source := hTo.comp_contMDiffOn hH
  have hHi' : ContMDiffOn (Model F) ((Model E).prod (𝓡 n)) ∞ H.symm H.target :=
    hHi.comp hFrom.contMDiffOn (fun _ hx => hx)
  have hDimY : 2 < Module.finrank ℝ F := by
    change 2 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ (Fin d → ℝ))))
    rw [finrank_euclideanSpace, Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact hd
  obtain ⟨_, _, _, _, _, _, _, _, hEmbedded, hSmoothCircle⟩ :=
    exists_smooth_belt_circle_with_embedded_return_arc (F := F) (n := n) H
      (hr₁.trans hr.1) hr.2 hHS hH' hHi' p q γ hLin hB hDimY
  refine ⟨hEmbedded, ?_⟩
  let D : Y ≃ₘ^∞⟮Model F, Model (Fin d → ℝ)⟯ Y :=
    { toEquiv := Equiv.refl Y, contMDiff_toFun := hFrom, contMDiff_invFun := hTo }
  have h := hSmoothCircle.map_diffeomorph D
  change HasSmoothCircleCrossingBelt (F := Fin d → ℝ) (fun u : ℝ => H (u • p.val, q))
    ((id : Y → Y) '' range (fun v : Sphere V => H (0, v))) at h
  rwa [image_id] at h

include eDim vDim in
set_option maxHeartbeats 3500000 in
/-- If the level below an index-one critical point is
path connected, the level above contains a loop crossing
the belt sphere once along a straight coordinate arc. -/
theorem exists_embedded_belt_crossing_circle_at_index_one_morse_transition
    (f : M → ℝ)
    (hf : ContMDiff (Model (ι → ℝ)) (Model ℝ) ∞ f) {c t : ℝ} {d : ℕ}
    (A : RegularLevelAtlas («I» := ι) f (c - t) d) (B : RegularLevelAtlas («I» := ι) f (c + t) d)
    (e : OpenPartialHomeomorph M (E × V))
    (he : ContMDiffOn (Model (ι → ℝ)) (Model (E × V)) ∞ e e.source)
    (hei : ContMDiffOn (Model (E × V)) (Model (ι → ℝ)) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, f x = c + quadraticMorseFunction (e x))
    {l u r₀ r₁ r₂ r₃ Rmax : ℝ}
    (ha : c - t ∈ Ioo l u) (hb : c + t ∈ Ioo l u)
    (ht : 0 < t) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hOuter : morseSurgeryRadius t r₃ ≤ Rmax) (hMax : Rmax < r₀ ^ 2)
    (hChart : ball (0 : E × V) r₀ ⊆ e.target)
    (hComp : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → x ≠ e.symm 0 →
      mfderiv (Model (ι → ℝ)) (Model ℝ) f x ≠ 0)
    [PathConnectedSpace {x : M // f x = c - t}]
    (p : Sphere E) (q : Sphere V) (hDim : 1 < Module.finrank ℝ V) :
    ∃ (H : OpenPartialHomeomorph (E × Sphere V) {x // f x = c + t}) (r : ℝ),
      r ∈ Ioo r₁ r₂ ∧ H.source = ball (0 : E) r₂ ×ˢ univ ∧
      (∀ z ∈ H.source, (H z).val = e.symm (positiveQuadraticMorseLevel t ht z).val) ∧
      ∃ γ : Path (H (-r • p.val, q)) (H (-r • p.val, q)),
        (∀ s : unitInterval, s.val ≤ 1 / 2 → γ s = H ((r * (4 * s.val - 1)) • p.val, q)) ∧
        (∀ s : unitInterval, γ s ∈ range (fun v : Sphere V => H (0, v)) ↔ s.val = 1 / 4) ∧
        (2 < d → ∃ loop : C(AddCircle (1 : ℝ), {x : M // f x = c + t}), IsClosedEmbedding loop ∧
          (∀ s : unitInterval, s.val ≤ 1 / 2 →
            loop (unitIntervalCircle s) = H ((r * (2 * s.val - 1 / 2)) • p.val, q)) ∧
          ∀ s : unitInterval, loop (unitIntervalCircle s) ∈ range (fun v : Sphere V => H (0, v)) ↔
            s.val = 1 / 4) := by
  obtain ⟨H, r, hr, hs, hH, _, γ, hLine, hBelt, hEmbedded⟩ :=
    exists_smooth_belt_crossing_circle_at_index_one_morse_transition (n := n) f hf A B
      e he hei hHeight ha hb ht hr₀ hr₁ h12 h23 hOuter hMax hChart hComp hRegular p q hDim
  exact ⟨H, r, hr, hs, hH, γ, hLine, hBelt, fun hd => (hEmbedded hd).1⟩

end EmbeddedCircle

end

end Uniruledness.AbelianCover
