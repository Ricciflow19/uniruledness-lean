import Uniruledness.AbelianCover.SmallPositiveProductFactor
import Uniruledness.AbelianCover.PositiveSliceCollarStretching

/-! Changing the base metric while keeping the normal sphere thin. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Slice := V (I ⊕ J)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem isCompact_productCoordinateSlice {K : Set (V I)} {L : Set (V J)}
    (hK : IsCompact K) (hL : IsCompact L) :
    IsCompact {z : Slice (I := I) (J := J) | firstCoordinateProjection z ∈ K ∧ secondCoordinateProjection z ∈ L} := by
  let P (p : V I × V J) : Slice (I := I) (J := J) := Sum.elim p.1 p.2
  have hP : Continuous P := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr i => exact (continuous_apply i).comp continuous_snd
  have hEq : P '' (K ×ˢ L) =
      {z : Slice (I := I) (J := J) | firstCoordinateProjection z ∈ K ∧ secondCoordinateProjection z ∈ L} := by
    ext z
    constructor
    · rintro ⟨⟨x, y⟩, hp, rfl⟩
      exact hp
    · intro hz
      exact ⟨(firstCoordinateProjection z, secondCoordinateProjection z), hz, Sum.elim_comp_inl_inr z⟩
  rw [← hEq]
  exact (hK.prod hL).image hP

set_option maxHeartbeats 3000000 in
/-- A sufficiently small positive normal sphere factor allows the
base metric to be changed through a slow PSC collar. The same profile
works on all charts of a finite cover, with exact product ends. -/
theorem coordinateSurgery_family_eventually_exists_base_straightening {Λ : Type*} [Finite Λ]
    (a : Λ → V I → Matrix I I ℝ) (b₀ b₁ : Λ → V J → Matrix J J ℝ)
    (K : Λ → Set (V I)) (L : Λ → Set (V J)) (hK : ∀ l, IsCompact (K l)) (hL : ∀ l, IsCompact (L l))
    (ha : ∀ l x, x ∈ K l → positiveSmoothCoordinateMetricAt (a l) x)
    (haSymm : ∀ l x i j, a l x i j = a l x j i)
    (hb₀Symm : ∀ l y i j, b₀ l y i j = b₀ l y j i)
    (hb₁Symm : ∀ l y i j, b₁ l y i j = b₁ l y j i)
    (hb₀PD : ∀ l y, y ∈ L l → (b₀ l y).PosDef) (hb₁PD : ∀ l y, y ∈ L l → (b₁ l y).PosDef)
    (hb₀ : ∀ l y, y ∈ L l → ∀ i j, ContDiffAt ℝ ∞ (fun z => b₀ l z i j) y)
    (hb₁ : ∀ l y, y ∈ L l → ∀ i j, ContDiffAt ℝ ∞ (fun z => b₁ l z i j) y) :
    ∀ᶠ c in 𝓝 (0 : ℝ), 0 < c → ∃ (T : ℝ) (τ : ℝ → ℝ), 0 < T ∧ ContDiff ℝ ∞ τ ∧
      (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ≤ 0, τ t = 0) ∧ (∀ t ≥ T, τ t = 1) ∧
      ∀ l s z, firstCoordinateProjection z ∈ K l → secondCoordinateProjection z ∈ L l →
        let b (t : ℝ) (y : V J) := (1 - τ t) • b₀ l y + τ t • b₁ l y
        let H := collarCoordinateMetric (fun t => productCoordinateMetric (fun x => c • a l x) (b t))
        positiveSmoothCoordinateMetricAt H (collarCoordinatePoint s z) := by
  let b (l : Λ) (u : ℝ) (y : V J) := (1 - u) • b₀ l y + u • b₁ l y
  have hPD (l : Λ) (p : ℝ × V J) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ L l) : (b l p.1 p.2).PosDef := by
    by_cases h : p.1 = 1
    · simpa only [b, h, sub_self, zero_smul, one_smul, zero_add] using hb₁PD l p.2 hp.2
    · exact ((hb₀PD l p.2 hp.2).smul (sub_pos.mpr (lt_of_le_of_ne hp.1.2 h))).add_posSemidef
        ((hb₁PD l p.2 hp.2).posSemidef.smul hp.1.1)
  have hB (l : Λ) (p : ℝ × V J) (hp : p.2 ∈ L l) (i j : J) :
      ContDiffAt ℝ ∞ (fun q : ℝ × V J => b l q.1 q.2 i j) p := by
    simp only [b, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((contDiffAt_const.sub contDiffAt_fst).mul ((hb₀ l p.2 hp i j).comp p contDiffAt_snd)).add
      (contDiffAt_fst.mul ((hb₁ l p.2 hp i j).comp p contDiffAt_snd))
  let D (l : Λ) := {z : Slice (I := I) (J := J) |
    firstCoordinateProjection z ∈ K l ∧ secondCoordinateProjection z ∈ L l}
  have hD (l : Λ) : IsCompact (D l) := isCompact_productCoordinateSlice (hK l) (hL l)
  have hSmall (l : Λ) := coordinateProductMetric_family_exists_small_positive_factor (a l) (b l)
    (hK l) (isCompact_Icc.prod (hL l)) (ha l) (hPD l) (fun p hp i j => hB l p hp.2 i j)
  choose c₀ hc₀ hC using hSmall
  have hNear : ∀ᶠ c in 𝓝 0, ∀ l, c < c₀ l := Filter.eventually_all.mpr fun l =>
    isOpen_Iio.eventually_mem (show (0 : ℝ) ∈ Iio (c₀ l) from hc₀ l)
  filter_upwards [hNear] with c hC₀ hc
  let P (l : Λ) (u : ℝ) := productCoordinateMetric (fun x => c • a l x) (b l u)
  have hP (l : Λ) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (z : Slice (I := I) (J := J)) (hz : z ∈ D l) :=
    hC l c hc (hC₀ l).le u z hz.1 ⟨hu, hz.2⟩
  have hSymm (l : Λ) (u : ℝ) (z : Slice (I := I) (J := J)) (i j : I ⊕ J) : P l u z i j = P l u z j i := by
    rcases i with i | i <;> rcases j with j | j <;>
      simp [P, productCoordinateMetric, b, haSymm, hb₀Symm, hb₁Symm]
  have hSmooth (l : Λ) (u : ℝ) (z : Slice (I := I) (J := J)) (hz : z ∈ D l) (i j : I ⊕ J) :
      ContDiffAt ℝ ∞ (fun p : ℝ × Slice (I := I) (J := J) => P l p.1 p.2 i j) (u, z) := by
    rcases i with i | i <;> rcases j with j | j
    · change ContDiffAt ℝ ∞ (fun p : ℝ × Slice (I := I) (J := J) =>
        c * a l (firstCoordinateProjection p.2) i j) (u, z)
      exact contDiffAt_const.mul (((ha l _ hz.1).2.1 i j).comp (u, z)
        ((firstCoordinateProjection (I := I) (J := J)).contDiff.contDiffAt.comp (u, z) contDiffAt_snd))
    · exact contDiffAt_const
    · exact contDiffAt_const
    · change ContDiffAt ℝ ∞ (fun p : ℝ × Slice (I := I) (J := J) =>
        b l p.1 (secondCoordinateProjection p.2) i j) (u, z)
      have hQ : ContDiffAt ℝ ∞ (fun p : ℝ × Slice (I := I) (J := J) =>
          (p.1, secondCoordinateProjection p.2)) (u, z) :=
        contDiffAt_fst.prodMk ((secondCoordinateProjection (I := I) (J := J)).contDiff.contDiffAt.comp
          (u, z) contDiffAt_snd)
      have h := (hB l (u, secondCoordinateProjection z) hz.2 i j).comp (u, z) hQ
      exact h
  obtain ⟨T, τ, hT, hτ, hRange, hInner, hOuter, hScalar⟩ := exists_positiveScalarCurvature_slow_collar_family
    P D hD zero_lt_one hSymm (fun l u _ z hz i j => (hSmooth l u z hz i j).of_le (by simp))
    (fun l u hu z hz => (Matrix.isUnit_iff_isUnit_det _).mp (hP l u hu z hz).1.1.isUnit)
    (fun l u hu z hz => (hP l u hu z hz).2)
  refine ⟨T, τ, hT, hτ, hRange, hInner, hOuter, ?_⟩
  intro l s z hx hy
  have hz : z ∈ D l := ⟨hx, hy⟩
  let H := collarCoordinateMetric (fun t => P l (τ t))
  have hSlicePD := (hP l (τ s) (hRange s) z hz).1.1
  have hTimes : ContDiffAt ℝ ∞ (fun p : ℝ × Slice (I := I) (J := J) => (τ p.1, p.2)) (s, z) :=
    (hτ.contDiffAt.comp (s, z) contDiffAt_fst).prodMk contDiffAt_snd
  have hHS (i j : I ⊕ J) : ContDiffAt ℝ ∞ (fun p : ℝ × Slice (I := I) (J := J) => P l (τ p.1) p.2 i j) (s, z) := by
    have h := (hSmooth l (τ s) z hz i j).comp (s, z) hTimes
    exact h
  refine ⟨?_, fun i j => ?_, (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hScalar l s z hz)⟩
  · simpa only [H, collarCoordinateMetric, collarCoordinateComponents_point] using
      fromBlocks_zero_posDef Matrix.PosDef.one hSlicePD
  · exact collarCoordinateMetric_contDiffAt _ _ _
      (fun a b => by simpa only [collarCoordinateComponents_point] using hHS a b) i j

end

end Uniruledness.AbelianCover
