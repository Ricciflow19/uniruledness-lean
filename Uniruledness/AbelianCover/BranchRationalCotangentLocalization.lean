import Uniruledness.AbelianCover.BranchAlgebraLocalization
import Uniruledness.AbelianCover.CotangentRationalLocalization
import Uniruledness.AbelianCover.CotangentAlgebraMaps

/-!
# Regular rational cotangent images on principal branch charts
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential

universe u

noncomputable section

variable {K A B L : Type u} [CommRing K] [CommRing A] [CommRing B] [Field L]
variable [Algebra K A] [Algebra K B] [Algebra K L] [Algebra A B] [Algebra A L]
variable [IsScalarTower K A B] [IsScalarTower K A L]

local instance {R : Type u} [CommRing R] [Algebra K R] (s : Fin 4 → R) :
    Algebra K (BranchAlgebra s) :=
  ((algebraMap R (BranchAlgebra s)).comp (algebraMap K R)).toAlgebra

local instance {R : Type u} [CommRing R] [Algebra K R] (s : Fin 4 → R) :
    IsScalarTower K R (BranchAlgebra s) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

set_option maxHeartbeats 4900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the four equations induces a ground algebra map
between the branch algebras. -/
def branchAlgebraBaseChangeAlgHom (s : Fin 4 → A) :
    BranchAlgebra s →ₐ[K] BranchAlgebra (algebraMap A B ∘ s) where
  toRingHom := branchAlgebraMap (algebraMap A B) s
  commutes' k := by
    rw [IsScalarTower.algebraMap_apply K A (BranchAlgebra s),
      IsScalarTower.algebraMap_apply K B (BranchAlgebra (algebraMap A B ∘ s)),
      branchAlgebraMap_algebraMap, ← IsScalarTower.algebraMap_apply K A B]

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A rational differential is regular on the localized branch algebra
if and only if multiplication by a power of the base denominator
makes it regular on the original branch algebra. -/
theorem branchRationalCotangentAway_mem_iff (r : A) [IsLocalization.Away r B]
    (hAB : Function.Injective (algebraMap A B)) (s : Fin 4 → A)
    (p : BranchAlgebra s →ₐ[K] L) (q : BranchAlgebra (algebraMap A B ∘ s) →ₐ[K] L)
    (hp : ∀ a : A, p (algebraMap A (BranchAlgebra s) a) = algebraMap A L a)
    (hq : q.comp (branchAlgebraBaseChangeAlgHom (K := K) (B := B) s) = p) (x : Ω[L⁄K]) :
    x ∈ (cotangentOfAlgHom q).range ↔
      ∃ n : ℕ, r ^ n • x ∈ (cotangentOfAlgHom p).range := by
  let P := BranchAlgebra s
  let t := algebraMap A B ∘ s
  let Q := BranchAlgebra t
  let m := branchAlgebraBaseChangeAlgHom (K := K) (B := B) s
  letI : Algebra P Q := m.toRingHom.toAlgebra
  letI : Algebra P L := p.toRingHom.toAlgebra
  letI : Algebra Q L := q.toRingHom.toAlgebra
  letI : IsScalarTower K P Q := IsScalarTower.of_algebraMap_eq (fun a => (m.commutes a).symm)
  letI : IsScalarTower K P L := IsScalarTower.of_algebraMap_eq (fun a => (p.commutes a).symm)
  letI : IsScalarTower K Q L := IsScalarTower.of_algebraMap_eq (fun a => (q.commutes a).symm)
  letI : IsScalarTower P Q L := IsScalarTower.of_algebraMap_eq (fun a => (DFunLike.congr_fun hq a).symm)
  letI : IsScalarTower A P L := IsScalarTower.of_algebraMap_eq (fun a => (hp a).symm)
  letI : IsLocalization.Away (algebraMap A P r) Q := branchAlgebraMap_isLocalizationAway r hAB s
  have h := kaehlerDifferential_range_away_mem_iff K P Q L (algebraMap A P r) x
  change x ∈ (cotangentOfAlgHom q).range ↔
    ∃ n : ℕ, ((algebraMap A P r) ^ n) • x ∈ (cotangentOfAlgHom p).range at h
  simpa only [← map_pow, IsScalarTower.algebraMap_smul P] using h

end

end Uniruledness.AbelianCover
