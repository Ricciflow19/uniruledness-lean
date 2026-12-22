import Uniruledness.AbelianCover.LogarithmicPolarHomeomorph
import Uniruledness.AbelianCover.OpenOverlapFundamentalGroup
import Uniruledness.AbelianCover.SimplyConnectedSphere

/-! The topology of the cap and annular overlap used in interior
framed surgery. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology

noncomputable section

universe u

variable {E V W : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private abbrev Sphere (V : Type u) [NormedAddCommGroup V] := sphere (0 : V) 1

private abbrev Cap (E V : Type u) [NormedAddCommGroup E] [NormedAddCommGroup V] (b : ℝ) :=
  {y : E × Sphere V | ‖y.1‖ < b}

private theorem unitSphere_isPathConnected {F : Type u}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hF : 1 < Module.rank ℝ F) :
    PathConnectedSpace (Sphere F) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hF (0 : F) (by norm_num))

/-- An open surgery cap is simply connected when its sphere factor
has dimension at least two. -/
theorem framedSurgeryCap_simplyConnected [FiniteDimensional ℝ V]
    {n : ℕ} [Fact (Module.finrank ℝ V = n + 1)]
    (hn : 1 < n) (q₀ : Sphere V) {b : ℝ} (hb : 0 < b) :
    SimplyConnectedSpace (Cap E V b) := by
  let A := ball (0 : E) b
  let T : Set (E × Sphere V) := {y | ‖y.1‖ < b}
  have hT : T = A ×ˢ (univ : Set (Sphere V)) := by
    ext y
    simp [T, A, Metric.mem_ball, dist_zero_right]
  let D := (Homeomorph.setCongr hT).trans
    ((Homeomorph.Set.prod A univ).trans
      ((Homeomorph.refl A).prodCongr (Homeomorph.Set.univ (Sphere V))))
  let : SimplyConnectedSpace (Sphere V) := simplyConnectedSpace_unitSphere hn q₀
  let : ContractibleSpace A := contractibleSpace_ball hb
  let : SimplyConnectedSpace (A × Sphere V) := simplyConnectedSpace_prod_of_simplyConnected _ _
  exact D.toHomotopyEquiv.simplyConnectedSpace

/-- The annulus in the cap is path connected when the radial
sphere and the cap sphere are path connected. -/
theorem framedSurgeryCap_overlap_isPathConnected
    (hE : 1 < Module.rank ℝ E) (hV : 1 < Module.rank ℝ V) (p₀ : Sphere E)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsPathConnected {y : Cap E V b | a < ‖y.1.1‖} := by
  let A : Set E := {z | ‖z‖ ∈ Ioo a b}
  let : PathConnectedSpace (Sphere E) := unitSphere_isPathConnected hE
  let : PathConnectedSpace (Sphere V) := unitSphere_isPathConnected hV
  have hb : 0 < b := ha.trans hab
  have hLog : Real.log a < Real.log b := Real.log_lt_log ha hab
  have hInterval : IsPathConnected (Ioo (Real.log a) (Real.log b)) :=
    (convex_Ioo _ _).isPathConnected (nonempty_Ioo.mpr hLog)
  have hSphere : IsPathConnected (univ : Set (Sphere E)) :=
    isPathConnected_univ
  have hA : IsPathConnected A := by
    have h := (hInterval.prod hSphere).image'
      ((logarithmicPolarHomeomorph p₀).continuousOn_toFun.mono (fun _ _ => mem_univ _))
    change IsPathConnected ((logarithmicPolarHomeomorph p₀) ''
      (Ioo (Real.log a) (Real.log b) ×ˢ (univ : Set (Sphere E)))) at h
    rw [logarithmicPolarHomeomorph_image_annulus, Real.exp_log ha, Real.exp_log hb] at h
    exact h
  let L := {y : Cap E V b | a < ‖y.1.1‖}
  have hImage : (Subtype.val : Cap E V b → E × Sphere V) '' L = A ×ˢ univ := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨hz, z.2⟩, mem_univ _⟩
    · intro hy
      exact ⟨⟨y, hy.1.2⟩, hy.1.1, rfl⟩
  apply Topology.IsEmbedding.subtypeVal.isInducing.isPathConnected_iff.mpr
  rw [hImage]
  exact hA.prod isPathConnected_univ

variable [TopologicalSpace W]

/-- If the retained piece is path connected, interior surgery with a
sphere of dimension at least two in the cap adds no generators to
its fundamental group. -/
theorem framedSurgery_fundamentalGroup_surjective_from_retained
    [FiniteDimensional ℝ V] {n : ℕ} [Fact (Module.finrank ℝ V = n + 1)]
    [PathConnectedSpace W] (hn : 1 < n) (q₀ : Sphere V)
    (hE : 1 < Module.rank ℝ E) (p₀ : Sphere E) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (e : OpenPartialHomeomorph W (Cap E V b)) (he : e.target = {y | a < ‖y.1.1‖})
    (x : W) (hx : x ∈ e.source) :
    Surjective (FundamentalGroup.map
      (⟨openOverlapGlueInl e, (openOverlapGlueInl_isOpenEmbedding e).continuous⟩ :
        C(W, OpenOverlapGlue e)) x) := by
  let : SimplyConnectedSpace (Cap E V b) := framedSurgeryCap_simplyConnected hn q₀ (ha.trans hab)
  have hv : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank, Fact.out (p := Module.finrank ℝ V = n + 1)]
    exact_mod_cast (show 1 < n + 1 by omega)
  have hOverlap : IsPathConnected e.target := he.symm ▸ framedSurgeryCap_overlap_isPathConnected hE hv p₀ ha hab
  have hSource : IsPathConnected e.source := by
    rw [isPathConnected_iff_pathConnectedSpace] at hOverlap ⊢
    exact e.toHomeomorphSourceTarget.symm.pathConnectedSpace
  exact openOverlapGlue_fundamentalGroup_surjective_of_simplyConnectedRight e hSource x hx

end

end Uniruledness.AbelianCover
