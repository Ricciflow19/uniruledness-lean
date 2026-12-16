import Uniruledness.AbelianCover.LowDimensionalMorseBandMaps
import Uniruledness.AbelianCover.CubeBoundaryHomotopyExtension
import Mathlib.Topology.Order.ProjIcc

/-! A low-dimensional cubical filling of a lower-band
boundary map can be replaced by a filling in the lower
band with the original boundary values. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {ι M : Type} [Fintype ι] [DecidableEq ι]
  [TopologicalSpace M] [ChartedSpace (ι → ℝ) M] [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (ι : Type*) [Fintype ι] := 𝓘(ℝ, ι → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 12500000 in
/-- A cubical filling in the full band can be replaced by
one in the lower band, preserving its original boundary
values when the cube dimension is below the upper indices. -/
theorem exists_cubical_filling_in_lower_morse_band
    (f : M → ℝ) (hf : ContMDiff (J ι) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (J ι) R f p = 0}.Finite)
    (hDistinct : InjOn f {p | mfderiv (J ι) R f p = 0})
    (hMorse : ∀ p, mfderiv (J ι) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := ι) f p) 0).det)
    {a c b η : ℝ} (hη : 0 < η) (hac : a + η ≤ c - η) (hcb : c + η ≤ b - η)
    (hRegA : ∀ y, f y ∈ Icc (a - η) (a + η) → mfderiv (J ι) R f y ≠ 0)
    (hRegB : ∀ y, f y ∈ Icc (b - η) (b + η) → mfderiv (J ι) R f y ≠ 0)
    (hRegC : ∀ y, f y ∈ Icc (c - η) (c + η) → mfderiv (J ι) R f y ≠ 0)
    {d : ℕ}
    (hIndex : ∀ y, f y ∈ Icc c b → mfderiv (J ι) R f y = 0 →
      d < morseCriticalIndex («I» := ι) f y)
    (F : C(I^(Fin d), ↥(f ⁻¹' Icc a b)))
    (hF : ∀ x ∈ Cube.boundary (Fin d), f (F x).val ≤ c) :
    ∃ G : C(I^(Fin d), ↥(f ⁻¹' Icc a c)),
      ∀ x ∈ Cube.boundary (Fin d), (G x).val = (F x).val := by
  let D := Fin d → ℝ
  let K := closedBall (0 : D) 1
  let L := sphere (0 : D) 1
  let e := cubeToSupNormDisk (Fin d)
  let eB := cubeBoundaryToSupNormSphere (Fin d)
  let q : C(D, I^(Fin d)) :=
    ⟨fun x i => projIcc 0 1 zero_le_one ((x i + 1) / 2),
      continuous_pi fun i => continuous_projIcc.comp (((continuous_apply i).add continuous_const).div_const 2)⟩
  have hq (x : K) : q x.val = e.symm x := by
    funext i
    change projIcc 0 1 zero_le_one ((x.val i + 1) / 2) = e.symm x i
    exact projIcc_val zero_le_one (e.symm x i)
  have hFq (x : D) (hx : x ∈ L) : f (F (q x)).val ≤ c := by
    let xL : L := ⟨x, hx⟩
    let xK : K := ⟨x, sphere_subset_closedBall hx⟩
    have hxB : e.symm xK = (eB.symm xL).val := rfl
    rw [show q x = (eB.symm xL).val from (hq xK).trans hxB]
    exact hF _ (eB.symm xL).property
  have hDim (y : M) (hy : f y ∈ Icc c b) (hp : mfderiv (J ι) R f y = 0) :
      finrank ℝ D < morseCriticalIndex («I» := ι) f y := by
    simpa [D, Module.finrank_fintype_fun_eq_card] using hIndex y hy hp
  obtain ⟨g, H, hH⟩ := exists_low_dimensional_map_into_lower_morse_band f hf hCompact hFinite
    hDistinct hMorse hη hac hcb hRegA hRegB hRegC hDim (F.comp q)
    (isCompact_closedBall _ _) (isCompact_sphere _ _) sphere_subset_closedBall hFq
  let G := g.comp (⟨e, e.continuous⟩ : C(I^(Fin d), K))
  let rev : C(I × Cube.boundary (Fin d), I × L) :=
    ⟨fun z => (unitInterval.symm z.1, eB z.2),
      unitInterval.continuous_symm.comp continuous_fst |>.prodMk (eB.continuous.comp continuous_snd)⟩
  let H' := H.comp rev
  have hStart (x : Cube.boundary (Fin d)) : H' (0, x) = G x.val := by
    change H (unitInterval.symm 0, eB x) = G x.val
    rw [unitInterval.symm_zero]
    exact (hH (eB x)).2
  obtain ⟨P, _, hP⟩ := exists_cube_boundary_homotopy_extension (Fin d) G H' hStart
  refine ⟨⟨fun x => P (1, x), P.continuous.comp (continuous_const.prodMk continuous_id)⟩, ?_⟩
  intro x hx
  let xB : Cube.boundary (Fin d) := ⟨x, hx⟩
  have he := congrArg Subtype.val (hP 1 xB)
  change (P (1, x)).val = (H (unitInterval.symm 1, eB xB)).val at he
  rw [unitInterval.symm_one] at he
  refine he.trans ((hH (eB xB)).1.trans ?_)
  have hq' : q (eB xB).val = x :=
    (hq (e x)).trans (e.symm_apply_apply x)
  exact congrArg (fun z => (F z).val) hq'

end

end Uniruledness.AbelianCover
