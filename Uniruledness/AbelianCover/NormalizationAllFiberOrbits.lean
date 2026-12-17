import Uniruledness.AbelianCover.NormalizationDeckFiberOrbit

/-!
# Deck orbits in all fibers of the normalization
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev G := NormalizationComplexDeckGroup
private abbrev p := normalizationComplexProjection

local instance projectiveHausdorff (I : Type) [Fintype I] : T2Space (ℙ ℂ (I → ℂ)) :=
  complexProjectivization_t2Space I

set_option maxHeartbeats 8200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Even over the branch divisors, two points of the same fiber are
related by a deck transformation. Openness of the normalization
projection and density of the unramified base extend the orbit
description to the closed relation given by the finite deck group. -/
theorem normalizationComplexProjection_fiber_deck_smul {q r : Z} (h : p q = p r) :
    ∃ g : G, g • q = r := by
  let S : Set (Z × Z) := ⋃ g : G, {x | g • x.1 = x.2}
  have hS : IsClosed S := isClosed_iUnion_of_finite (fun g =>
    isClosed_eq ((continuous_const_smul g).comp continuous_fst) continuous_snd)
  suffices hClose : (q, r) ∈ closure S by rw [hS.closure_eq] at hClose; exact mem_iUnion.mp hClose
  rw [mem_closure_iff]
  intro N hN hN₀
  obtain ⟨U, W, hU, hW, hqU, hrW, hUW⟩ := isOpen_prod_iff.mp hN q r hN₀
  have hOpen : IsOpen (p '' U ∩ p '' W) :=
    (normalizationComplexProjection_isOpenMap U hU).inter (normalizationComplexProjection_isOpenMap W hW)
  have hP : p q ∈ p '' U ∩ p '' W :=
    ⟨⟨q, hqU, rfl⟩, ⟨r, hrW, h.symm⟩⟩
  obtain ⟨y, ⟨hyU, hyW⟩, hy⟩ := toricComplexBranchComplement_dense.inter_open_nonempty
    (p '' U ∩ p '' W) hOpen ⟨p q, hP⟩
  obtain ⟨q', hq', hQ⟩ := hyU
  obtain ⟨r', hr', hR⟩ := hyW
  have hY : p q' ∈ toricComplexBranchComplement := hQ.symm ▸ hy
  let E := normalizationComplexDeckFiberEquiv q' hY
  let z := (⟨r', hR.trans hQ.symm⟩ : {x : Z | p x = p q'})
  obtain ⟨g, hg⟩ := E.surjective z
  have hOrbit : g • q' = r' := congrArg Subtype.val hg
  exact ⟨(q', r'), hUW ⟨hq', hr'⟩, mem_iUnion.mpr ⟨g, hOrbit⟩⟩

end

end Uniruledness.AbelianCover
