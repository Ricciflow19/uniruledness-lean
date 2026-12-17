import Uniruledness.AbelianCover.SphereBasepointTransport
import Uniruledness.AbelianCover.FramedSurgeryCapLowHomotopy

/-! A sphere in the overlap of a surgery can kill a based class whose
basepoint lies elsewhere in the retained part. -/

namespace Uniruledness.AbelianCover

open Function Metric Set
open scoped OnePoint Topology.Homotopy

noncomputable section

universe u

variable {E V W U : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace W] [TopologicalSpace U] [SimplyConnectedSpace W]

private abbrev Cap (b : ℝ) := {v : E × sphere (0 : V) 1 | ‖v.1‖ < b}

set_option maxHeartbeats 3200000 in
/-- A freely homotopic overlap sphere represents a lift of the
original based class to the retained part, via a path in that part.
The lift is killed after the cap is attached. -/
theorem exists_secondHomotopy_lift_killed_by_rebased_overlap_sphere
    {b : ℝ} (e : OpenPartialHomeomorph U (Cap (E := E) (V := V) b))
    (i : C(U, W)) (x : U) (f : C(OnePoint ℂ, W)) (hf : f ∞ = i x)
    (g : C(OnePoint ℂ, U)) (hg : ∀ z, g z ∈ e.source)
    (hFree : f.Homotopic (i.comp g)) (γ : Path x (g ∞))
    (hDim : 3 < Module.finrank ℝ V) :
    let j : C(U, OpenOverlapGlue e) :=
      ⟨openOverlapGlueInl e, (openOverlapGlueInl_isOpenEmbedding e).continuous⟩
    ∃ k : HomotopyGroup (Fin 2) U x,
      homotopyGroupInducedMap i (rfl : i x = i x) k = Quotient.mk'' (onePointComplexGenLoop f hf) ∧
      homotopyGroupInducedMap j (rfl : j x = j x) k = 1 := by
  intro j
  let q := onePointComplexGenLoop g (rfl : g ∞ = g ∞)
  let k : HomotopyGroup (Fin 2) U x := Quotient.mk'' (squareRebase q γ)
  refine ⟨k, ?_, ?_⟩
  · rw [show k = Quotient.mk'' (squareRebase q γ) from rfl, homotopyGroupInducedMap_mk]
    change Quotient.mk'' (postcomposeGenLoop i rfl (squareRebase q γ)) =
      Quotient.mk'' (onePointComplexGenLoop f hf)
    rw [postcomposeGenLoop_squareRebase]
    have hq : postcomposeGenLoop i rfl q = onePointComplexGenLoop (i.comp g) rfl :=
      GenLoop.ext _ _ (fun _ => rfl)
    rw [hq]
    exact Quotient.sound
      (onePointComplexGenLoop_homotopicRel_squareRebase_of_simplyConnected hf rfl hFree (γ.map i.continuous)).symm
  · let z₀ := (OnePoint.infty : OnePoint ℂ)
    let p : GenLoop (Fin 2) (OnePoint ℂ) z₀ :=
      onePointComplexGenLoop (ContinuousMap.id (OnePoint ℂ)) (rfl : (ContinuousMap.id _) ∞ = z₀)
    let l : HomotopyGroup (Fin 2) (OnePoint ℂ) z₀ := Quotient.mk'' p
    have h := framedSurgery_overlap_secondHomotopy_map_eq_one e g hg z₀ hDim l
    change homotopyGroupInducedMap (N := Fin 2) (j.comp g) (rfl : (j.comp g) z₀ = j (g z₀)) l = 1 at h
    rw [homotopyGroupInducedMap_comp (N := Fin 2) g (rfl : g z₀ = g z₀) j
      (rfl : j (g z₀) = j (g z₀))] at h
    change homotopyGroupInducedMap j (rfl : j (g z₀) = j (g z₀))
      (homotopyGroupInducedMap g (rfl : g z₀ = g z₀) (Quotient.mk'' p)) = 1 at h
    rw [homotopyGroupInducedMap_mk] at h
    have hq : postcomposeGenLoop g (rfl : g z₀ = g z₀) p = q := GenLoop.ext _ _ (fun _ => rfl)
    change homotopyGroupInducedMap j (rfl : j (g z₀) = j (g z₀))
      (Quotient.mk'' (postcomposeGenLoop g (rfl : g z₀ = g z₀) p)) = 1 at h
    rw [hq] at h
    exact homotopyGroupInducedMap_squareRebase_eq_one j q γ h

end

end Uniruledness.AbelianCover
