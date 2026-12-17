import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Algebra.Order.Floor.Semiring

/-! A smooth map on an extended fundamental interval
gives a smooth periodic map when its end germs match. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y]
  [ChartedSpace F Y]

private abbrev R := 𝓘(ℝ, ℝ)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

omit [TopologicalSpace Y] in
/-- Near a real parameter the periodic extension is the
original map composed with translation by the floor. -/
theorem periodic_extension_eventuallyEq_translated
    (f : ℝ → Y) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (hMatch : ∀ x ∈ Ioo (-ε) ε, f (x + 1) = f x) (t : ℝ) :
    (fun x => f (Int.fract x)) =ᶠ[𝓝 t] (f ∘ fun x => x - (⌊t⌋ : ℝ)) := by
  let z : ℤ := ⌊t⌋
  let u (x : ℝ) := x - (z : ℝ)
  have hU : Continuous u := continuous_id.sub continuous_const
  have ht : u t ∈ Ico 0 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  by_cases hz : u t = 0
  · have hWin : u t ∈ Ioo (-ε) ε := by rw [hz]; exact ⟨neg_lt_zero.mpr hε, hε⟩
    filter_upwards [(hU.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hWin))] with x hx
    change u x ∈ Ioo (-ε) ε at hx
    by_cases hxpos : 0 ≤ u x
    · have hFloor : ⌊x⌋ = z := Int.floor_eq_iff.mpr
        ⟨by dsimp [u] at hxpos; linarith, by dsimp [u] at hx; linarith [hx.2]⟩
      change f (x - (⌊x⌋ : ℝ)) = f (x - (z : ℝ))
      rw [hFloor]
    · have hFloor : ⌊x⌋ = z - 1 := Int.floor_eq_iff.mpr (by
        push_cast
        have hNeg := lt_of_not_ge hxpos
        dsimp [u] at hx hNeg
        exact ⟨by linarith [hx.1], by linarith⟩)
      have he : Int.fract x = u x + 1 := by
        change x - (⌊x⌋ : ℝ) = x - (z : ℝ) + 1
        rw [hFloor]
        push_cast
        ring
      exact (congrArg f he).trans (hMatch _ hx)
  · have ht' : u t ∈ Ioo 0 1 := ⟨ht.1.lt_of_ne (Ne.symm hz), ht.2⟩
    filter_upwards [(hU.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht'))] with x hx
    change u x ∈ Ioo 0 1 at hx
    have hFloor : ⌊x⌋ = z := Int.floor_eq_iff.mpr (by
      dsimp [u] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    change f (x - (⌊x⌋ : ℝ)) = f (x - (z : ℝ))
    rw [hFloor]

/-- The real periodic lift is smooth across the gluing
point if the original map has matching translated germs. -/
theorem contMDiff_periodic_extension_of_matching_germs
    (f : ℝ → Y) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (hSmooth : ContMDiffOn R (J F) ∞ f (Ioo (-ε) (1 + ε)))
    (hMatch : ∀ x ∈ Ioo (-ε) ε, f (x + 1) = f x) :
    ContMDiff R (J F) ∞ (fun x => f (Int.fract x)) := by
  intro t
  let u (x : ℝ) := x - (⌊t⌋ : ℝ)
  have hU : ContMDiff R R ∞ u := (show ContDiff ℝ ∞ u from contDiff_id.sub contDiff_const).contMDiff
  have ht : u t ∈ Ico 0 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have hNear : u t ∈ Ioo (-ε) (1 + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hLoc := (hSmooth.contMDiffAt (isOpen_Ioo.mem_nhds hNear)).comp t (hU t)
  exact hLoc.congr_of_eventuallyEq (periodic_extension_eventuallyEq_translated f hε hε₁ hMatch t)

/-- The periodic lift is immersive if the original map
has injective derivatives on its extended interval. -/
theorem injective_mfderiv_periodic_extension_of_matching_germs
    [IsManifold 𝓘(ℝ, F) ∞ Y]
    (f : ℝ → Y) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    (hSmooth : ContMDiffOn R (J F) ∞ f (Ioo (-ε) (1 + ε)))
    (hImm : ∀ x ∈ Ioo (-ε) (1 + ε), Injective (mfderiv R (J F) f x))
    (hMatch : ∀ x ∈ Ioo (-ε) ε, f (x + 1) = f x) (t : ℝ) :
    Injective (mfderiv R (J F) (fun x => f (Int.fract x)) t) := by
  let u (x : ℝ) := x - (⌊t⌋ : ℝ)
  have ht : u t ∈ Ico 0 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have hNear : u t ∈ Ioo (-ε) (1 + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hU : HasDerivAt u 1 t := by
    have h : HasDerivAt (fun x : ℝ => x - (⌊t⌋ : ℝ)) 1 t := (hasDerivAt_id t).sub_const _
    exact h
  have hU' : Injective (mfderiv R R u t) := by
    rw [mfderiv_eq_fderiv, hU.hasFDerivAt.fderiv]
    change Injective ((1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℝ))
    intro x y h
    change x * 1 = y * 1 at h
    simpa using h
  rw [(periodic_extension_eventuallyEq_translated f hε hε₁ hMatch t).mfderiv_eq,
    mfderiv_comp t ((hSmooth.contMDiffAt (isOpen_Ioo.mem_nhds hNear)).mdifferentiableAt (by simp))
      hU.differentiableAt.mdifferentiableAt]
  exact (hImm (u t) hNear).comp hU'

end

end Uniruledness.AbelianCover
