import Uniruledness.AbelianCover.LogarithmicPolarHomeomorph
import Uniruledness.AbelianCover.OpenCoverSimplyConnectedPiece
import Uniruledness.AbelianCover.SimplyConnectedSphere

/-! A punctured real ball of dimension at least three is simply
connected. -/

namespace Uniruledness.AbelianCover

open Function Metric Set

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (Module.finrank ℝ V = n + 1)]

/-- In dimension at least three, a punctured ball is a product of a
contractible radial interval and a simply connected sphere. -/
theorem isSimplyConnected_puncturedRealBall
    (hn : 1 < n) (q₀ : sphere (0 : V) 1) {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (ball (0 : V) r \ {0}) := by
  let A := Iio (Real.log r)
  let B := sphere (0 : V) 1
  let e := logarithmicPolarHomeomorph q₀
  let F := e.restrOpen (A ×ˢ (univ : Set B)) (isOpen_Iio.prod isOpen_univ)
  have hSource : F.source = A ×ˢ univ := by
    rw [OpenPartialHomeomorph.restrOpen_source, logarithmicPolarHomeomorph_source, univ_inter]
  have hTarget : F.target = ball (0 : V) r \ {0} := by
    rw [← F.image_source_eq_target, hSource]
    ext v
    constructor
    · rintro ⟨⟨s, q⟩, hS, rfl⟩
      change e (s, q) ∈ ball (0 : V) r \ {0}
      have hNorm : ‖e (s, q)‖ = Real.exp s := norm_logarithmicPolarHomeomorph q₀ s q
      have hs : Real.exp s < r := (Real.lt_log_iff_exp_lt hr).mp hS.1
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, hNorm]
        exact hs
      · exact norm_pos_iff.mp (hNorm.symm ▸ Real.exp_pos s)
    · intro hv
      have hNe : v ≠ 0 := hv.2
      have hT : v ∈ e.target := hNe
      refine ⟨e.symm v, ⟨?_, mem_univ _⟩, e.right_inv hT⟩
      change Real.log ‖v‖ < Real.log r
      have hNorm : ‖v‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hv.1
      exact Real.log_lt_log (norm_pos_iff.mpr hNe) hNorm
  let : ContractibleSpace A := (convex_Iio _).contractibleSpace
    ⟨Real.log r - 1, show Real.log r - 1 < Real.log r from sub_lt_self _ zero_lt_one⟩
  let : SimplyConnectedSpace B := simplyConnectedSpace_unitSphere hn q₀
  let : SimplyConnectedSpace (A × B) := simplyConnectedSpace_prod_of_simplyConnected _ _
  let sourceChart := (Homeomorph.setCongr hSource).trans
    ((Homeomorph.Set.prod A univ).trans
      ((Homeomorph.refl A).prodCongr (Homeomorph.Set.univ B)))
  let D := (sourceChart.symm.trans F.toHomeomorphSourceTarget).trans (Homeomorph.setCongr hTarget)
  exact D.symm.toHomotopyEquiv.simplyConnectedSpace

end

end Uniruledness.AbelianCover
