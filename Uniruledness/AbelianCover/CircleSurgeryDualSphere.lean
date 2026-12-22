import Uniruledness.AbelianCover.TwoDiskSphereGluing
import Uniruledness.AbelianCover.SimplyConnectedCircleDiskExtension
import Uniruledness.AbelianCover.SimplyConnectedMarkedCircleSurgery
import Uniruledness.AbelianCover.SimplyConnectedCircleFamilyExterior

/-! On a simply connected common exterior, each cap has a sphere
meeting its belt at just one prescribed point and avoiding all the
other belts. The cap disc is given by the original surgery coordinates. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold OnePoint

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))
private abbrev D := closedBall (0 : ℂ) 1
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1

variable {M Y ι : Type} [Finite ι] [TopologicalSpace M] [TopologicalSpace Y]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]
  {A : ι → FramedInteriorCircleTube (J n) M (n + 1)}
  {a b : ℝ} {ρ : ι → M → ℝ} {hρ : ∀ i, Continuous (ρ i)}

namespace FramedCircleFamilySurgeryCover

/-- The belt sphere of a cap is its zero section in the complex
disk coordinate. -/
def beltSphere (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hb : 0 < b) (i : ι) (q : Sphere n) : Y :=
  S.cap i ⟨(0, q), by simpa using hb⟩

/-- The radial disk for a given normal direction lies in the cap. -/
def beltCrossingDisk (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (q : Sphere n) {r : ℝ} (hr : 0 < r) (hrb : r < b) (i : ι) (z : D) : Y :=
  S.cap i ⟨(r • z.val, q), by
    have h := mem_closedBall_zero_iff.mp z.property
    change ‖(r • z.val : ℂ)‖ < b
    rw [show ‖(r • z.val : ℂ)‖ = r * ‖z.val‖ from by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]]
    exact (mul_le_of_le_one_right hr.le h).trans_lt hrb⟩

/-- The belt sphere is disjoint from the common retained exterior. -/
theorem beltSphere_not_mem_exterior
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (ha : 0 < a) (hb : 0 < b) (i : ι) (q : Sphere n) :
    S.beltSphere hb i q ∉ range S.exterior := by
  rintro ⟨x, hx⟩
  obtain ⟨r, p, v, hr, _, he⟩ :=
    (S.overlap i x ⟨(0, q), by simpa using hb⟩).mp hx
  have hP := congrArg Prod.fst he
  change (0 : ℂ) = r • p.val at hP
  have hNorm : ‖r • p.val‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans hr.1),
      mem_sphere_zero_iff_norm.mp p.property, mul_one]
  rw [← hP, norm_zero] at hNorm
  exact (ha.trans hr.1).ne' hNorm.symm

set_option maxHeartbeats 9000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- A simply connected retained exterior fills the parallel attaching
circle. Gluing its filling disk to the original cap disk gives a
continuous sphere whose intersection with the entire belt family is
the one prescribed point in the distinguished cap. -/
theorem exists_dual_sphere_of_simplyConnected_exterior
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (ha : 0 < a) (hab : a < b) (hRad : ∀ i, b < (A i).radius)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ)
    (hSC : SimplyConnectedSpace (circleFamilySurgeryExterior a hρ))
    (i : ι) (q : Sphere n) {r : ℝ} (har : a < r) (hrb : r < b) :
    ∃ F : C(OnePoint ℂ, Y),
      (∀ z : D, F (wallSphereDiskChart 0 z) = S.beltCrossingDisk q (ha.trans har) hrb i z) ∧
      (∀ z : D, F (wallSphereDiskChart 1 z) ∈ range S.exterior) ∧
      F ((0 : ℂ) : OnePoint ℂ) = S.beltSphere (ha.trans hab) i q ∧
      ∀ j z v, F z = S.beltSphere (ha.trans hab) j v →
        j = i ∧ z = ((0 : ℂ) : OnePoint ℂ) ∧ v = q := by
  let U := circleFamilySurgeryExterior a hρ
  let : SimplyConnectedSpace U := hSC
  let := circleSurgeryCapEuclideanChartedSpace n b
  have hr := ha.trans har
  have hNorm : ‖r • q.val‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp q.property, mul_one]
  let γ (p : Circle) : U := ⟨(A i).tube (p, r • q.val), by
    intro j
    by_cases h : i = j
    · subst j
      rw [hRadius i p _ (hNorm.trans_le hrb.le), hNorm]
      exact har
    · have hSrc : (p, r • q.val) ∈ (A i).tube.source :=
        (A i).tube_source.symm ▸ ⟨mem_univ _, mem_ball_zero_iff.mpr (hNorm.trans_lt (hrb.trans (hRad i)))⟩
      rw [hOff j (fun hz => disjoint_left.mp (hDisj h) ((A i).tube.map_source hSrc) hz)]
      exact hab⟩
  have hγ : Continuous γ := by
    apply Continuous.subtype_mk
    apply (A i).tube.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
    intro p
    exact (A i).tube_source.symm ▸ ⟨mem_univ _, mem_ball_zero_iff.mpr (hNorm.trans_lt (hrb.trans (hRad i)))⟩
  let γ' : C(Circle, U) := ⟨fun p => γ p⁻¹, hγ.comp continuous_inv⟩
  obtain ⟨G, hG⟩ := exists_circle_disk_extension γ'
  let Out : C(D, Y) := ⟨S.exterior ∘ G, S.exterior_local.contMDiff.continuous.comp G.continuous⟩
  let In : C(D, Y) := ⟨S.beltCrossingDisk q hr hrb i, by
    apply (S.cap_local i).contMDiff.continuous.comp
    apply Continuous.subtype_mk
    have hC : Continuous (fun z : D => (r • z.val : ℂ)) := (continuous_subtype_val : Continuous (fun z : D => z.val)).const_smul r
    exact hC.prodMk continuous_const⟩
  have hEquator (z : Circle) : In (exceptionalWallLeftBoundary z) = Out (exceptionalWallRightBoundary z) := by
    have he : exceptionalWallRightBoundary z = sphereToClosedUnitDisk ℂ (z⁻¹ : Circle) := Subtype.ext rfl
    change In (exceptionalWallLeftBoundary z) = S.exterior (G (exceptionalWallRightBoundary z))
    rw [he, hG]
    have hγ' : γ' z⁻¹ = γ z := by change γ (z⁻¹)⁻¹ = γ z; rw [inv_inv]
    rw [hγ']
    exact ((S.overlap i (γ z) _).mpr ⟨r, z, q, ⟨har, hrb⟩, rfl, rfl⟩).symm
  obtain ⟨F, hF, hF'⟩ := exists_twoDiskSphere_map In Out hEquator
  let z₀ : D := ⟨0, mem_closedBall_self zero_le_one⟩
  have hAtZero : F ((0 : ℂ) : OnePoint ℂ) = S.beltSphere (ha.trans hab) i q := by
    change F (wallSphereDiskChart 0 z₀) = _
    rw [hF]
    change S.cap i ⟨(r • (0 : ℂ), q), _⟩ = S.cap i ⟨(0, q), _⟩
    congr 1
    exact Subtype.ext (by simp)
  refine ⟨F, hF, fun z => ⟨G z, (hF' z).symm⟩, hAtZero, ?_⟩
  intro j z v hz
  rcases wallSphereDiskChart_cover z with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · have he : In w = S.beltSphere (ha.trans hab) j v := (hF w).symm.trans hz
    have hij : i = j := by
      by_contra h
      exact disjoint_left.mp (S.disjoint_caps h) (mem_range_self _)
        (show In w ∈ range (S.cap j) from ⟨_, he.symm⟩)
    subst j
    have hCap := S.cap_injective i he
    have hv : q = v := congrArg (fun z : circleSurgeryCap n b => z.val.2) hCap
    have hZero : r • w.val = (0 : ℂ) := congrArg (fun z : circleSurgeryCap n b => z.val.1) hCap
    have hw : w.val = 0 := (smul_eq_zero.mp hZero).resolve_left hr.ne'
    exact ⟨rfl, congrArg ((↑) : ℂ → OnePoint ℂ) hw, hv.symm⟩
  · exact (S.beltSphere_not_mem_exterior ha (ha.trans hab) j v
      (show S.beltSphere (ha.trans hab) j v ∈ range S.exterior from ⟨G w, (hF' w).symm.trans hz⟩)).elim

/-- In a simply connected source, the exact simultaneous surgery
has a continuous dual sphere for any selected cap and any chosen
normal direction, with no intersections with the remaining belts. -/
theorem exists_dual_sphere_of_simplyConnected_source
    [T2Space M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b) (hRad : ∀ i, b < (A i).radius)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hBelow : ∀ i, ρ i ⁻¹' Iio b = (A i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ)
    (i : ι) (q : Sphere n) {r : ℝ} (har : a < r) (hrb : r < b) :
    ∃ F : C(OnePoint ℂ, Y),
      (∀ z : D, F (wallSphereDiskChart 0 z) = S.beltCrossingDisk q (ha.trans har) hrb i z) ∧
      (∀ z : D, F (wallSphereDiskChart 1 z) ∈ range S.exterior) ∧
      F ((0 : ℂ) : OnePoint ℂ) = S.beltSphere (ha.trans hab) i q ∧
      ∀ j z v, F z = S.beltSphere (ha.trans hab) j v →
        j = i ∧ z = ((0 : ℂ) : OnePoint ℂ) ∧ v = q := by
  have hSC := framedCircleFamilyExterior_simplyConnected hn q A hDisj ha hab hRad ρ hρ hRadius hBelow hOff
  exact S.exists_dual_sphere_of_simplyConnected_exterior ha hab hRad hDisj hRadius hOff hSC i q har hrb

end FramedCircleFamilySurgeryCover

end

end Uniruledness.AbelianCover
