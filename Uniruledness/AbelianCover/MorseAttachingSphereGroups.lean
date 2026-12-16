import Uniruledness.AbelianCover.SimplyConnectedSphere
import Uniruledness.AbelianCover.SmoothMorseSphereTransport
import Uniruledness.AbelianCover.FundamentalGroupProductModels
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! A two-dimensional negative disk contributes one
normal generator. The attaching groups of larger disks
are trivial. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The fundamental group of the boundary of a real
two-dimensional disk is infinite cyclic. -/
def fundamentalGroupSphereEquivInt_of_finrank_two
    (hDim : finrank ℝ E = 2) {r : ℝ} (hr : 0 < r) (p : sphere (0 : E) r) :
    FundamentalGroup (sphere (0 : E) r) p ≃* Multiplicative ℤ := by
  let L : E ≃ₗᵢ[ℝ] ℂ := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ ℂ)
    (finCongr (hDim.trans Complex.finrank_real_complex.symm))
  have hSphere : sphere (0 : E) 1 = L.toHomeomorph ⁻¹' sphere (0 : ℂ) 1 := by
    ext x
    change x ∈ sphere (0 : E) 1 ↔ L x ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, L.norm_map]
  let H : sphere (0 : E) r ≃ₜ Circle :=
    (unitSphereScaleHomeomorph hr).symm.trans (L.toHomeomorph.sets hSphere)
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let C := AddCircle.homeomorphCircle'.symm
  exact (fundamentalGroupHomeomorphEquiv H p).trans
    ((fundamentalGroupHomeomorphEquiv C (H p)).trans (AddCircle.windingNumberIso (C (H p))))

/-- A disk with real dimension at least three has a
simply connected attaching sphere. -/
theorem simplyConnectedSpace_sphere_of_three_le_finrank
    (hDim : 3 ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r) (p : sphere (0 : E) r) :
    SimplyConnectedSpace (sphere (0 : E) r) := by
  let n := finrank ℝ E - 1
  let : Fact (finrank ℝ E = n + 1) := ⟨by dsimp [n]; omega⟩
  let H := unitSphereScaleHomeomorph (A := E) hr
  let : SimplyConnectedSpace (sphere (0 : E) 1) :=
    simplyConnectedSpace_unitSphere (d := n) (by dsimp [n]; omega) (H.symm p)
  exact H.symm.toHomotopyEquiv.simplyConnectedSpace

/-- The image of an infinite cyclic group normally
generates the same subgroup as the image of one generator. -/
theorem normalClosure_range_eq_singleton_of_equiv_int
    {G H : Type*} [Group G] [Group H] (f : G →* H) (D : G ≃* Multiplicative ℤ) :
    Subgroup.normalClosure (range f) =
      Subgroup.normalClosure {f (D.symm (Multiplicative.ofAdd 1))} := by
  let g := D.symm (Multiplicative.ofAdd 1)
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x, rfl⟩
    let n : ℤ := Multiplicative.toAdd (D x)
    have hEq : g ^ n = x := by
      apply D.injective
      rw [map_zpow, show D g = Multiplicative.ofAdd 1 from D.apply_symm_apply _]
      apply Multiplicative.toAdd.injective
      change n • (1 : ℤ) = n
      simp
    rw [← hEq, map_zpow]
    exact zpow_mem (Subgroup.subset_normalClosure (mem_singleton _)) _
  · apply Subgroup.normalClosure_mono
    rintro _ rfl
    exact mem_range_self g

/-- A nondegenerate index-two disk contributes a single
normal generator represented by its attaching circle. -/
theorem normalClosure_attachingSphere_range_of_finrank_two
    {X : Type*} [TopologicalSpace X] (hDim : finrank ℝ E = 2) {r : ℝ} (hr : 0 < r)
    (A : C(sphere (0 : E) r, X)) (p : sphere (0 : E) r) :
    ∃ g : FundamentalGroup X (A p),
      Subgroup.normalClosure (range (FundamentalGroup.map A p)) = Subgroup.normalClosure {g} :=
  ⟨_, normalClosure_range_eq_singleton_of_equiv_int _ (fundamentalGroupSphereEquivInt_of_finrank_two hDim hr p)⟩

/-- The attaching map of a sphere of dimension at least
two contributes no fundamental group relation. -/
theorem normalClosure_attachingSphere_range_of_three_le_finrank
    {X : Type*} [TopologicalSpace X] (hDim : 3 ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r)
    (A : C(sphere (0 : E) r, X)) (p : sphere (0 : E) r) :
    Subgroup.normalClosure (range (FundamentalGroup.map A p)) = ⊥ := by
  let : SimplyConnectedSpace (sphere (0 : E) r) := simplyConnectedSpace_sphere_of_three_le_finrank hDim hr p
  rw [Subgroup.normalClosure_eq_bot_iff]
  rintro _ ⟨g, rfl⟩
  rw [show g = 1 from Subsingleton.elim _ _, map_one]
  exact mem_singleton 1

end

end Uniruledness.AbelianCover
