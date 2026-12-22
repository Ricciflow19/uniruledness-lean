import Uniruledness.AbelianCover.FramedCircleFamilySurgeryCover
import Uniruledness.AbelianCover.FramedSurgeryCapTopology

/-! The actual overlaps of a framed circle surgery family are connected
annuli in the specified original tubes. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1

variable {M Y ι : Type} [Finite ι] [TopologicalSpace M] [TopologicalSpace Y] {n : ℕ}
  [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]
  {A : ι → FramedInteriorCircleTube (J n) M (n + 1)}
  {a b : ℝ} {ρ : ι → M → ℝ} {hρ : ∀ i, Continuous (ρ i)}

namespace FramedCircleFamilySurgeryCover

/-- Any point in the retained exterior which meets a cap lies inside
that cap's original tube, at its original annulus coordinates. -/
theorem exterior_mem_tube_target_of_cap
    {U : Opens M} (S : FramedCircleFamilySurgeryCover A a b U Y)
    (ha : 0 < a) (hRad : ∀ i, b < (A i).radius)
    (i : ι) (x : U) (hx : S.exterior x ∈ range (S.cap i)) :
    x.val ∈ (A i).tube.target := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨r, p, q, hr, he, _⟩ := (S.overlap i x y).mp hy.symm
  have hNorm : ‖r • q.val‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans hr.1), mem_sphere_zero_iff_norm.mp q.property, mul_one]
  rw [he]
  apply (A i).tube.map_source
  rw [(A i).tube_source]
  exact ⟨mem_univ _, mem_ball_zero_iff.mpr (hNorm.trans_lt (hr.2.trans (hRad i)))⟩

set_option maxHeartbeats 5500000 in
/-- The common exterior and each cap meet in a path-connected
annulus parametrized by the actual radius and sphere coordinates. -/
theorem overlap_isPathConnected
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b)
    (hRad : ∀ i, b < (A i).radius)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ)
    (i : ι) :
    IsPathConnected (range S.exterior ∩ range (S.cap i)) := by
  let := circleSurgeryCapEuclideanChartedSpace n b
  let X := Ioo a b × Circle × Sphere n
  let : PathConnectedSpace (Ioo a b) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioo a b).isPathConnected (nonempty_Ioo.mpr hab))
  have hDim : 1 < Module.rank ℝ (Euc (n + 1)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n + 1 by omega)
  let : PathConnectedSpace (Sphere n) := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hDim _ zero_le_one)
  let g₀ : C(X, ℂ × Sphere n) :=
    ⟨fun z => (z.1.val • z.2.1.val, z.2.2), by dsimp [X]; fun_prop⟩
  have hP (z : X) : ‖(g₀ z).1‖ = z.1.val := by
    change ‖z.1.val • z.2.1.val‖ = z.1.val
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans z.1.property.1),
      mem_sphere_zero_iff_norm.mp z.2.1.property, mul_one]
  let g : C(X, circleSurgeryCap n b) := ⟨fun z => ⟨g₀ z, (hP z).trans_lt z.1.property.2⟩,
    g₀.continuous.subtype_mk _⟩
  let h : C(X, Y) := ⟨fun z => S.cap i (g z), (S.cap_local i).contMDiff.continuous.comp g.continuous⟩
  have hRange : range h = range S.exterior ∩ range (S.cap i) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      let r := z.1.val
      let p := z.2.1
      let q := z.2.2
      have hr := z.1.property
      have hNorm : ‖r • q.val‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans hr.1), mem_sphere_zero_iff_norm.mp q.property, mul_one]
      have hSrc : (p, r • q.val) ∈ (A i).tube.source := (A i).tube_source.symm ▸
        ⟨mem_univ _, mem_ball_zero_iff.mpr (hNorm.trans_lt (hr.2.trans (hRad i)))⟩
      let x₀ := (A i).tube (p, r • q.val)
      have hKeep : ∀ j, a < ρ j x₀ := by
        intro j
        by_cases he : i = j
        · subst j
          change a < ρ i ((A i).tube (p, r • q.val))
          rw [hRadius i p _ (hNorm.trans_le hr.2.le), hNorm]
          exact hr.1
        · rw [hOff j (fun h => disjoint_left.mp (hDisj he) ((A i).tube.map_source hSrc) h)]
          exact hab
      let x : circleFamilySurgeryExterior a hρ := ⟨x₀, hKeep⟩
      refine ⟨⟨x, (S.overlap i x (g z)).mpr ⟨r, p, q, hr, rfl, rfl⟩⟩, ⟨g z, rfl⟩⟩
    · rintro ⟨⟨x, rfl⟩, y, hy⟩
      obtain ⟨r, p, q, hr, hx, hY⟩ := (S.overlap i x y).mp hy.symm
      let z : X := (⟨r, hr⟩, p, q)
      exact ⟨z, (congrArg (S.cap i) (Subtype.ext hY.symm)).trans hy⟩
  rw [← hRange]
  exact isPathConnected_range h.continuous

end FramedCircleFamilySurgeryCover

end

end Uniruledness.AbelianCover
