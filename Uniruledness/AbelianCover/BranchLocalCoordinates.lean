import Uniruledness.AbelianCover.BranchDifferentials
import Uniruledness.AbelianCover.BranchTripleChart
import Uniruledness.AbelianCover.TransverseCoordinates

/-!
# Étale coordinates for branch ratios on an affine principal open
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential

private theorem branchLocalRatio_map {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (s : Fin 4 → R) (v : Rˣ) (i : Fin 3) :
    g (branchLocalRatio s v i) = branchLocalRatio (g ∘ s) (v.map g.toMonoidHom) i := by
  exact map_mul g _ _

universe u

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
variable {F : Type*} [Field F]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
/-- Once a unit denominator is chosen, independent differentials of the active
sections give an étale coordinate list on a principal open. Inactive ratios
remain units there. -/
theorem branchRatios_exist_etaleCoordinates (f : A →+* F) (z : A) (hz : f z ≠ 0)
    (b : Module.Basis (Fin 3) A Ω[A⁄k]) (x : Fin 3 → A) (hb : ∀ i, b i = D k A (x i))
    (s : Fin 4 → A) (v : Aˣ) (B : Finset (Fin 3))
    (hZero : ∀ i ∈ B, f (s i.castSucc) = 0)
    (hUnit : ∀ i ∉ B, IsUnit (s i.castSucc))
    (hInd : LinearIndependent F
      (fun i : (B : Set (Fin 3)) => branchDifferentialAt f b (s i.val.castSucc))) :
    ∃ (r : Fin 3 → A) (d : A), z ∣ d ∧ f d ≠ 0 ∧
      (let S := Localization.Away d
       let g := algebraMap A S
       let w := v.map g.toMonoidHom
       (∀ i ∈ B, g (r i) = branchLocalRatio (g ∘ s) w i) ∧
       (∀ i ∉ B, IsUnit (branchLocalRatio (g ∘ s) w i)) ∧
       Etale (cubeChartCoordinateMap k S (g ∘ r))) := by
  let a : Fin 3 → A := branchLocalRatio s v
  let sB (i : (B : Set (Fin 3))) : A := s i.val.castSucc
  have hZeroB (i : (B : Set (Fin 3))) : f (sB i) = 0 := hZero i.val i.property
  have hIndB : LinearIndependent F (branchDifferentialAt f b ∘ sB) := hInd
  have hActive := branchDifferentials_ratio_independent (k := k) f b sB (fun _ => v) hZeroB hIndB
  have hActive' : LinearIndependent F
      (fun i : (B : Set (Fin 3)) => fun j => f (b.repr (D k A (a i)) j)) := by
    change LinearIndependent F
      (fun i : (B : Set (Fin 3)) => branchDifferentialAt (k := k) f b (a i))
    simpa only [a, sB, branchLocalRatio] using hActive
  obtain ⟨r, d, hr, hd, hfd, he⟩ :=
    exists_transverseCoordinateOpen k A f z hz b x a hb B hActive'
  refine ⟨r, d, hd, hfd, ?_, ?_, he⟩
  · intro i hi
    let g := algebraMap A (Localization.Away d)
    exact (congrArg g (hr i hi)).trans (branchLocalRatio_map g s v i)
  · intro i hi
    exact (Units.isUnit _).mul ((hUnit i hi).map (algebraMap A (Localization.Away d)))

end Uniruledness.AbelianCover
