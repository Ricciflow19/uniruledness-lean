import Uniruledness.AbelianCover.CompactCollaredSecondHomotopyFinite
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! A collar push and its interior inclusion induce isomorphisms
on second homotopy at the pushed basepoint. -/

namespace Uniruledness.AbelianCover

open Function
open scoped Topology.Homotopy

noncomputable section

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [SimplyConnectedSpace M]

set_option maxHeartbeats 4800000 in
/-- The forward map of an idempotent homotopy equivalence
induces a bijective second-homotopy map at any point. -/
theorem secondHomotopy_induced_bijective_of_idempotent_homotopyEquiv
    (E : ContinuousMap.HomotopyEquiv M N) (hIdem : ∀ x, E (E.invFun (E x)) = E x) (x : M) :
    Bijective (homotopyGroupInducedMap (N := Fin 2) (x := x) (y := E x) E.toFun rfl) := by
  let : SimplyConnectedSpace N := E.simplyConnectedSpace_iff.mp inferInstance
  let r := E.toFun
  let j := E.invFun
  let y := r x
  let x' := j y
  let R := homotopyGroupInducedMap (N := Fin 2) (x := x) (y := y) r rfl
  let J := homotopyGroupInducedMap (N := Fin 2) (x := y) (y := x') j rfl
  let R' := homotopyGroupInducedMap (N := Fin 2) (x := x') (y := y) r (hIdem x)
  obtain ⟨L⟩ := E.left_inv
  obtain ⟨H⟩ := E.right_inv
  have hJR : Bijective (J.comp R) := by
    rw [← homotopyGroupInducedMap_comp r (show r x = y from rfl) j (show j y = x' from rfl)]
    exact secondHomotopy_induced_bijective_of_id_homotopy L.symm x
  have hRJ : Bijective (R'.comp J) := by
    rw [← homotopyGroupInducedMap_comp j (show j y = x' from rfl) r (show r x' = y from hIdem x)]
    have hB (z w : N) (hw : (r.comp j) z = w) :
        Bijective (homotopyGroupInducedMap (N := Fin 2) (x := z) (y := w) (r.comp j) hw) := by
      subst w
      exact secondHomotopy_induced_bijective_of_id_homotopy H.symm z
    exact hB y y (hIdem x)
  have hComp : R'.comp (J.comp R) = R := by
    rw [← homotopyGroupInducedMap_comp r (show r x = y from rfl) j (show j y = x' from rfl)]
    rw [← homotopyGroupInducedMap_comp (j.comp r) (show (j.comp r) x = x' from rfl) r (hIdem x)]
    exact homotopyGroupInducedMap_congr hIdem _ _
  constructor
  · exact (show Injective (J ∘ R) from hJR.1).of_comp
  · intro a
    obtain ⟨b, hb⟩ := hRJ.2 a
    obtain ⟨z, hz⟩ := hJR.2 (J b)
    refine ⟨z, ?_⟩
    have he : R' ((J.comp R) z) = a := by
      rw [hz]
      exact hb
    change (R'.comp (J.comp R)) z = a at he
    rwa [hComp] at he

end

end Uniruledness.AbelianCover
