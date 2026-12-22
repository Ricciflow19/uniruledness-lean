import Uniruledness.AbelianCover.FramedTwoSphereSurgeryMarkedMorseTrace
import Uniruledness.AbelianCover.FramedTwoSphereTraceAttachingFlow

/-! The native framed surgery trace has a gradient-like flow with
its exact stable sphere on the incoming marked level. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ
private abbrev S := J (Fin 7 → ℝ)
private abbrev L := J (Fin 6 → ℝ)
private abbrev E := J (Euc 6)
private abbrev OutsideModel := ℝ × Euc 6
private abbrev Core := sphere (0 : Euc 3) 1
private abbrev Belt := sphere (0 : Euc 4) 1

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] 
  [ChartedSpace (Euc 6) M] [IsManifold (E) ∞ M]

/-- A native trace marked by its incoming manifold, outgoing surgery,
and the stable set of its attached sphere. -/
def HasFramedTwoSphereSurgeryNativeTraceFlow (τ r : ℝ) (attach : Core → M)
    (C : Type) [TopologicalSpace C] [ChartedSpace (Euc 6) C] : Prop :=
  ∃ (N : Type) (tN : TopologicalSpace N),
    letI := tN
    ∃ cN : ChartedSpace (Fin 7 → ℝ) N,
      letI := cN
      ∃ mN : IsManifold (S) ∞ N,
        letI := mN
        T2Space N ∧ SigmaCompactSpace N ∧
        ∃ (g : N → ℝ) (p : N),
          ContMDiff (S) R ∞ g ∧ g p = 0 ∧ {y | mfderiv (S) R g y = 0} = {p} ∧
          HasPSCMorseChart (I := Fin 7) g p 6 ∧
          (∃ K : OpenPartialHomeomorph N (Euc 3 × Euc 4),
            p ∈ K.source ∧ K p = 0 ∧
            ContMDiffOn (S) (J (Euc 3 × Euc 4)) ∞ K K.source ∧
            ContMDiffOn (J (Euc 3 × Euc 4)) (S) ∞ K.symm K.target ∧
            ∀ y ∈ K.source, g y = quadraticMorseFunction (K y)) ∧
          (∀ lo hi, -(τ + r ^ 2) < lo → hi < τ + r ^ 2 → IsCompact (g ⁻¹' Icc lo hi)) ∧
          ∃ (A₀ : RegularLevelAtlas (I := Fin 7) g (-τ) 6)
            (A₁ : RegularLevelAtlas (I := Fin 7) g τ 6),
            letI := A₀.chartedSpace
            letI := A₁.chartedSpace
            ∃ (D₀ : M ≃ₘ^∞⟮E, L⟯ {x // g x = -τ})
              (_D₁ : C ≃ₘ^∞⟮E, L⟯ {x // g x = τ})
              (lo hi : ℝ) (B : CompactGradientLikeFlow (D := Fin 7 → ℝ) g),
              lo < -τ ∧ 0 < hi ∧
              (∀ y, g y ∈ Icc lo hi → mfderiv (S) R g y ≠ 0 →
                (0 : ℝ) < mfderiv (S) R g y (B.field y)) ∧
              (∃ K : OpenPartialHomeomorph N (Euc 3 × Euc 4),
                ContMDiffOn (S) (J (Euc 3 × Euc 4)) ∞ K K.source ∧
                ContMDiffOn (J (Euc 3 × Euc 4)) (S) ∞ K.symm K.target ∧ K p = 0 ∧
                (∀ y ∈ K.source, g y = quadraticMorseFunction (K y)) ∧
                ∃ U : Set N, IsOpen U ∧ p ∈ U ∧ U ⊆ K.source ∧
                  ∀ y ∈ U, B.field y = morseChartGradientField K y) ∧
              ∀ y : {y // g y = -τ},
                (Tendsto (fun t => B.flow (y.val, t)) atTop (𝓝 p)) ↔
                  ∃ z : Core, D₀ (attach z) = y

set_option maxHeartbeats 26400000 in
set_option synthInstance.maxHeartbeats 1050000 in
/-- A framed surgery trace with its native smooth level markings, its
unique critical center, and a flow identifying the incoming stable slice
with the specified framed attaching sphere. -/
theorem exists_framedTwoSphereSurgery_native_trace_flow
    (T : OpenPartialHomeomorph (Core × Euc 4) M) {R₀ : ℝ}
    (hSrc : T.source = univ ×ˢ ball (0 : Euc 4) R₀)
    (hSmooth : ContMDiffOn ((𝓡 2).prod (J (Euc 4))) E ∞ T T.source)
    (hInv : ContMDiffOn E ((𝓡 2).prod (J (Euc 4))) ∞ T.symm T.target)
    (p₀ : Core) (q : Belt)
    {τ r s : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hrs : r < s) (hs : s < R₀)
    (ρ : M → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ s → ρ (T (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio s = T '' (univ ×ˢ ball (0 : Euc 4) s))
    (e : OpenPartialHomeomorph (⟨{x | r < ρ x}, isOpen_lt continuous_const hρ⟩ : Opens M)
      (twoSphereSurgeryCap s))
    (hES : e.source = {x | ρ x.val < s}) (hET : e.target = {y | r < ‖y.val.1‖})
    (hPolar : ∀ x ∈ e.source, ∃ a : ℝ, ∃ p : Core, ∃ q : Belt,
      a ∈ Ioo r s ∧ x.val = T (p, a • q.val) ∧ (e x).val = (a • p.val, q)) :
    letI := twoSphereSurgeryCapEuclideanChartedSpace s
    ∀ (_he : ContMDiffOn (E) (E) ∞ e e.source)
      (_hei : ContMDiffOn (E) (E) ∞ e.symm e.target),
      letI := openOverlapChartedSpace (E := Euc 6) e
      HasFramedTwoSphereSurgeryNativeTraceFlow τ r (fun z => T (z, 0)) (OpenOverlapGlue e) := by
  let := twoSphereSurgeryCapEuclideanChartedSpace s
  intro he hei
  let := openOverlapChartedSpace (E := Euc 6) e
  unfold HasFramedTwoSphereSurgeryNativeTraceFlow
  let U : Opens M := ⟨{x | r < ρ x}, isOpen_lt continuous_const hρ⟩
  let : ChartedSpace (OutsideModel) (ℝ × U) := productSelfChartedSpace
  let : IsManifold (J (OutsideModel)) ∞ (ℝ × U) := by
    rw [show J (OutsideModel) = (J ℝ).prod (J (Euc 6)) from modelWithCornersSelf_prod]
    exact IsManifold.prod ℝ U
  let Y := twoSphereSurgeryTraceHandle (-(τ + r ^ 2)) (τ + r ^ 2) (τ + 2 * s ^ 2)
  let : ChartedSpace (OutsideModel) Y := realLinearChartedSpace (twoSphereSurgeryTraceHandleCoordinates)
  let : IsManifold (J (OutsideModel)) ∞ Y :=
    realLinearChartedSpace_isManifold (M := Y) (n := ∞) (twoSphereSurgeryTraceHandleCoordinates)
  obtain ⟨G, hG, hGi, hHaus, y₀, g, h₀, _, _, hRight, _, hCompact, ht₀, _, H₀, _, _, hDisk, _, _,
    hSigma, hg, hHeight, hCrit, hQuadratic, hPSC, A₀, A₁, D₀, D₁, hD₀, _⟩ :=
    exists_framedTwoSphereSurgery_marked_morseTrace T hSrc hSmooth hInv p₀ q hτ hr hrs hs ρ hρ hRadius hBelow e hES hET hPolar he hei
  let W := OpenOverlapGlue G
  let tW : TopologicalSpace W := inferInstance
  let := openOverlapChartedSpace (E := OutsideModel) G
  let := openOverlapGlue_isManifold G hG hGi
  let D_W := diffeomorphToRealLinearChartedSpace (M := W) (n := ∞) (circleSurgeryTraceRealCoordinates 4)
  let D_Y := diffeomorphToRealLinearChartedSpace (M := Y) (n := ∞) (twoSphereSurgeryTraceHandleCoordinates)
  let cW := realLinearChartedSpace (M := W) (circleSurgeryTraceRealCoordinates 4)
  let := cW
  let mW := realLinearChartedSpace_isManifold (M := W) (n := ∞) (circleSurgeryTraceRealCoordinates 4)
  let := mW
  let : T2Space W := hHaus
  let : SigmaCompactSpace W := hSigma
  let := A₀.chartedSpace
  let := A₁.chartedSpace
  let j := openOverlapGlueInr G
  let p := j y₀
  obtain ⟨_, hLoc⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions G hG hGi
  have hj : IsLocalDiffeomorph (J (Euc 3 × Euc 4)) (S) ∞ j := fun y =>
    ((D_Y.isLocalDiffeomorph y).comp _ _ (hLoc y)).comp _ _ (D_W.isLocalDiffeomorph (j y))
  have hCrit' (x : W) : mfderiv (S) R g x = 0 ↔ x = p := by
    change x ∈ {y | mfderiv (S) R g y = 0} ↔ _
    rw [hCrit, mem_singleton_iff]
  let l := -(τ + r ^ 2 / 2)
  let u := τ + r ^ 2 / 2
  have hPosR := sq_pos_of_pos hr
  have hBl : l < -τ := by dsimp [l]; linarith
  have hBu : 0 < u := by dsimp [u]; linarith
  have hK := hCompact l u (by dsimp [l]; linarith) (by dsimp [u]; linarith)
  have hLR (x : W) (hx : g x = l) : mfderiv (S) R g x ≠ 0 := by
    intro h
    have hX := (hCrit' x).mp h
    rw [hX, hHeight] at hx
    linarith
  have hUR (x : W) (hx : g x = u) : mfderiv (S) R g x ≠ 0 := by
    intro h
    have hX := (hCrit' x).mp h
    rw [hX, hHeight] at hx
    linarith
  have hM (x : W) (_ : g x ∈ Icc l u) (hx : mfderiv (S) R g x = 0) :
      HasPSCMorseChart (I := Fin 7) g x 6 :=
    ((hCrit' x).mp hx).symm ▸ hPSC
  let m (z : Core) := (D₀ (T (z, 0))).val
  have hMark (z : Core) :
      ∃ y : Y, y.val = (negativeQuadraticMorseLevel τ hτ (z, (0 : Euc 4))).val ∧ j y = m z := by
    let z' : twoSphereSurgeryTraceLowerDisk s := ⟨(z, 0), mem_univ _, mem_ball_self (hr.trans hrs)⟩
    let y := (twoSphereSurgeryTraceLowerHandleLevel hτ (hr.trans hrs) ht₀ z').val
    refine ⟨y, rfl, ?_⟩
    change _ = (D₀ (T z'.val)).val
    rw [hD₀]
    exact (hDisk z').symm
  have hε : 0 < r ^ 2 := sq_pos_of_pos hr
  have hLo : l < 0 - τ := by simpa using hBl
  have hY : max (-(τ + r ^ 2)) (-τ - r ^ 2) = -(τ + r ^ 2) := max_eq_left (by linarith)
  let Y' := twoSphereSurgeryTraceHandle (max (-(τ + r ^ 2)) (-τ - r ^ 2)) (τ + r ^ 2) (τ + 2 * s ^ 2)
  have hYY : Y' = Y := by
    dsimp [Y', Y]
    rw [hY]
  let jY (y : Y') : Y := ⟨y.val, hYY ▸ y.property⟩
  let j' (y : Y') : W := j (jY y)
  have hLocY : IsLocalDiffeomorph (J (Euc 3 × Euc 4)) (J (Euc 3 × Euc 4)) ∞ jY :=
    isLocalDiffeomorph_to_opens (isLocalDiffeomorph_opensInclusion Y') Y (fun y => hYY ▸ y.property)
  have hj' : IsLocalDiffeomorph (J (Euc 3 × Euc 4)) (S) ∞ j' := fun y =>
    (hLocY y).comp _ _ (hj (jY y))
  have hjInj : Injective j' := fun x y h =>
    Subtype.ext (congrArg (fun z : Y => z.val) ((openOverlapGlueInr_isOpenEmbedding G).injective h))
  have hJ' (y : Y') : g (j' y) = (0 : ℝ) + quadraticMorseFunction y.val :=
    (hRight (jY y)).trans (zero_add _).symm
  let y' : Y' := ⟨y₀.val, hYY.symm ▸ y₀.property⟩
  have hMark' (z : Core) : ∃ y : Y',
      y.val = (negativeQuadraticMorseLevel τ hτ (z, (0 : Euc 4))).val ∧
        j' y = m z := by
    obtain ⟨y, hy, hM⟩ := hMark z
    exact ⟨⟨y.val, hYY.symm ▸ y.property⟩, hy, hM⟩
  have hSep (x : W) (_ : g x ∈ Icc l u) (h : mfderiv (S) R g x = 0) (hne : x ≠ p) :
      g x ∉ Icc (0 - τ) 0 := (hne ((hCrit' x).mp h)).elim
  obtain ⟨lo, hi, B, hlo, hhi, hPos, hModel, hStable, _⟩ :=
    exists_framedTwoSphereTrace_attachingSphere_flow g hg hK hLR hUR
      (by simp : Fintype.card (Fin 7) = 6 + 1) hM hτ hr (hr.trans hrs) hε hLo hBu
      y' h₀ j' hj' hjInj hJ' ((hCrit' p).mpr rfl) hSep m hMark'
  refine ⟨W, tW, cW, mW, hHaus, hSigma, g, p, hg, hHeight, hCrit, hPSC, ?_, hCompact,
    A₀, A₁, D₀, D₁, lo, hi, B, ?_, hhi, hPos, ?_, ?_⟩
  · obtain ⟨K, hP, h₀, hK, hKi, hKQ⟩ := hQuadratic
    exact ⟨K, hP, h₀, hK, hKi, fun y hy => by rw [hKQ y hy, hHeight, zero_add]⟩
  · simpa using hlo
  · obtain ⟨K, hK, hKi, hK₀, hKQ, hKU⟩ := hModel
    exact ⟨K, hK, hKi, hK₀, fun y hy => by simpa only [zero_add] using hKQ y hy, hKU⟩
  · intro y
    have h := hStable y.val (by simpa using y.property)
    constructor
    · intro hLimit
      obtain ⟨z, hz⟩ := h.mp hLimit
      exact ⟨z, Subtype.ext hz⟩
    · rintro ⟨z, hz⟩
      exact h.mpr ⟨z, congrArg (fun w : {y : W // g y = -τ} => w.val) hz⟩

end

end Uniruledness.AbelianCover
