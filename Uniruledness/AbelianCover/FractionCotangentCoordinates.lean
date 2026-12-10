import Uniruledness.AbelianCover.FractionalLogCotangentFrame

/-!
# Coordinates of regular differentials after extension to the fraction field
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential Module

universe u

noncomputable section

variable (K A L : Type u) [CommRing K] [CommRing A] [IsDomain A] [Field L]
variable [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Extension of a regular covector to the fraction field applies the
coefficient ring inclusion to its coordinates in the localized basis. -/
theorem fractionCotangentBasis_repr_map {ι : Type*} (b : Basis ι A Ω[A⁄K]) (i : ι) (x : Ω[A⁄K]) :
    (fractionCotangentBasis K A L b).repr (KaehlerDifferential.map K K A L x) i =
      algebraMap A L (b.repr x i) := by
  let C := fractionCotangentBasis K A L b
  let p := KaehlerDifferential.map K K A L
  let f : Ω[A⁄K] →ₗ[A] L := ((C.coord i).restrictScalars A).comp p
  let g : Ω[A⁄K] →ₗ[A] L := (Algebra.linearMap A L).comp (b.coord i)
  have h : f = g := by
    apply b.ext
    intro j
    change C.repr (p (b j)) i = algebraMap A L (b.repr (b j) i)
    rw [← fractionCotangentBasis_apply K A L b j]
    change C.repr (C j) i = algebraMap A L (b.repr (b j) i)
    classical
    by_cases e : j = i <;> simp [Basis.repr_self, Finsupp.single_apply, e]
  exact LinearMap.congr_fun h x

end

end Uniruledness.AbelianCover
