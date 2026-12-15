import Uniruledness.AbelianCover.SimplyConnectedChartCover
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected

/-! A sphere of dimension at least two is simply connected, using
its two stereographic charts. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} [Fact (Module.finrank ℝ E = d + 1)]

private abbrev S := sphere (0 : E) 1
private abbrev Coord (d : ℕ) := EuclideanSpace ℝ (Fin d)

omit [FiniteDimensional ℝ E] in
private theorem stereographic_source_simplyConnected (p : S (E := E)) :
    IsSimplyConnected (stereographic' d p).source := by
  let c := stereographic' d p
  let D := c.toHomeomorphSourceTarget.trans
    ((Homeomorph.setCongr (stereographic'_target p)).trans (Homeomorph.Set.univ (Coord d)))
  exact D.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance

private theorem stereographic_antipode_overlap_pathConnected (p : S (E := E)) (hd : 1 < d) :
    IsPathConnected ((stereographic' d p).source ∩ (stereographic' d (-p)).source) := by
  let c := stereographic' d p
  have h0 : c (-p) = 0 := by
    change (stereographic' d p) (-p) = 0
    simp only [stereographic', OpenPartialHomeomorph.trans_apply, stereographic_apply_neg]
    exact (OrthonormalBasis.fromOrthogonalSpanSingleton d (ne_zero_of_mem_unit_sphere p)).repr.map_zero
  have hp : -p ∈ c.source := by
    rw [show c.source = {p}ᶜ from stereographic'_source p]
    exact (ne_neg_of_mem_unit_sphere ℝ p).symm
  have hRank : 1 < Module.rank ℝ (Coord d) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hd
  have ht : c.target = univ := stereographic'_target p
  have hImage : c.symm '' ({0}ᶜ : Set (Coord d)) = c.source ∩ (stereographic' d (-p)).source := by
    rw [stereographic'_source (-p)]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ c.target := ht.symm ▸ mem_univ _
      refine ⟨c.map_target hz', ?_⟩
      intro h
      have hEq : c.symm z = -p := mem_singleton_iff.mp h
      exact hz (mem_singleton_iff.mpr ((c.right_inv hz').symm.trans ((congrArg c hEq).trans h0)))
    · rintro ⟨hx, hx'⟩
      refine ⟨c x, ?_, c.left_inv hx⟩
      intro h
      have hz : c x = 0 := mem_singleton_iff.mp h
      exact hx' (mem_singleton_iff.mpr (c.injOn hx hp (hz.trans h0.symm)))
  rw [← hImage]
  exact (isPathConnected_compl_singleton_of_one_lt_rank hRank 0).image'
    (c.continuousOn_invFun.mono (fun z _ => ht.symm ▸ mem_univ z))

/-- In every real Euclidean dimension at least two, the unit sphere
has trivial fundamental group. -/
theorem simplyConnectedSpace_unitSphere (hd : 1 < d) (p : S (E := E)) :
    SimplyConnectedSpace (S (E := E)) := by
  let U : Bool → Set (S (E := E)) := fun b =>
    (stereographic' d (if b then -p else p)).source
  have hUV : IsPathConnected (U false ∩ U true) := stereographic_antipode_overlap_pathConnected p hd
  obtain ⟨o, ho⟩ := hUV.nonempty
  have hO : ∀ b, o ∈ U b := by
    intro b
    cases b
    · exact ho.1
    · exact ho.2
  apply simplyConnectedSpace_of_commonPoint_chartCover U (fun b => (stereographic' d _).open_source)
    ?_ (fun b => stereographic_source_simplyConnected (if b then -p else p)) ?_ o hO
  · intro x
    by_cases hx : x = p
    · refine ⟨true, ?_⟩
      change x ∈ (stereographic' d (-p)).source
      rw [stereographic'_source, hx]
      exact ne_neg_of_mem_unit_sphere ℝ p
    · refine ⟨false, ?_⟩
      change x ∈ (stereographic' d p).source
      rwa [stereographic'_source, mem_compl_iff, mem_singleton_iff]
  · intro b b'
    cases b <;> cases b'
    · rw [inter_self]
      exact (stereographic_source_simplyConnected p).isPathConnected
    · exact hUV
    · rwa [inter_comm]
    · rw [inter_self]
      exact (stereographic_source_simplyConnected (-p)).isPathConnected

end

end Uniruledness.AbelianCover
