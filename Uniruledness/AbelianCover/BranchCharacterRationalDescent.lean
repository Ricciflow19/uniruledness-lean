import Uniruledness.AbelianCover.BranchRationalCotangentLocalization
import Uniruledness.AbelianCover.RationalCharacterPrincipalDescent

/-!
# Descend regular and logarithmic character lattices on branch charts
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential

universe u

noncomputable section

variable {K A B F L : Type u} [CommRing K] [CommRing A] [Field F] [Field L]
variable [Algebra K A] [Algebra K F] [Algebra K L] [Algebra A F] [Algebra A L] [Algebra F L]
variable [IsScalarTower K A F] [IsScalarTower K A L] [IsScalarTower K F L] [IsScalarTower A F L]

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

set_option maxHeartbeats 5400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The rational image of ordinary branch differentials, regarded as
a lattice over the base affine ring. -/
def branchRegularRationalLattice (s : Fin 4 → A) (p : BranchAlgebra s →ₐ[K] L)
    (hp : ∀ a : A, p (algebraMap A (BranchAlgebra s) a) = algebraMap A L a) : Submodule A Ω[L⁄K] := by
  letI : Algebra (BranchAlgebra s) L := p.toRingHom.toAlgebra
  letI : IsScalarTower K (BranchAlgebra s) L :=
    IsScalarTower.of_algebraMap_eq (fun k => (p.commutes k).symm)
  letI : IsScalarTower A (BranchAlgebra s) L :=
    IsScalarTower.of_algebraMap_eq (fun a => (hp a).symm)
  exact (KaehlerDifferential.map K K (BranchAlgebra s) L).range.restrictScalars A

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
theorem branchRegularRationalLattice_mem_iff (s : Fin 4 → A) (p : BranchAlgebra s →ₐ[K] L)
    (hp : ∀ a : A, p (algebraMap A (BranchAlgebra s) a) = algebraMap A L a) (x : Ω[L⁄K]) :
    x ∈ branchRegularRationalLattice s p hp ↔ ∃ m : Ω[BranchAlgebra s⁄K], cotangentOfAlgHom p m = x :=
  Iff.rfl

variable [CommRing B] [Algebra K B] [Algebra A B] [Algebra B F] [Algebra B L]
variable [IsScalarTower K A B] [IsScalarTower K B F] [IsScalarTower K B L]
variable [IsScalarTower A B F] [IsScalarTower A B L] [IsScalarTower B F L]
variable [IsDomain A] [IsDomain B] [IsFractionRing A F] [IsFractionRing B F]

set_option maxHeartbeats 6800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The image of the ordinary branch cotangent module localizes over
the base principal open. -/
theorem branchRegularRationalLattice_away (r : A) [IsLocalization.Away r B]
    (hAB : Function.Injective (algebraMap A B)) (s : Fin 4 → A)
    (p : BranchAlgebra s →ₐ[K] L) (q : BranchAlgebra (algebraMap A B ∘ s) →ₐ[K] L)
    (hp : ∀ a : A, p (algebraMap A (BranchAlgebra s) a) = algebraMap A L a)
    (hq : ∀ b : B, q (algebraMap B (BranchAlgebra (algebraMap A B ∘ s)) b) = algebraMap B L b)
    (hCompat : q.comp (branchAlgebraBaseChangeAlgHom (K := K) (B := B) s) = p) :
    Submodule.span B (branchRegularRationalLattice s p hp : Set Ω[L⁄K]) =
      branchRegularRationalLattice (algebraMap A B ∘ s) q hq := by
  ext x
  rw [submodule_span_localizationAway_mem_iff _ r x]
  simpa only [branchRegularRationalLattice_mem_iff, LinearMap.mem_range] using
    (branchRationalCotangentAway_mem_iff r hAB s p q hp hCompat x).symm

set_option maxHeartbeats 7300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A mixed-chart comparison gives the denominator condition needed
to descend the regular character lattice on the original affine. -/
theorem branchCharacterLocalDenominators_iff {ι : Type*}
    (s : Fin 4 → A) (t : ι → A) (y : L) (E : Submodule F Ω[L⁄K])
    (p : BranchAlgebra s →ₐ[K] L)
    (hp : ∀ a : A, p (algebraMap A (BranchAlgebra s) a) = algebraMap A L a)
    (r : A) [IsLocalization.Away r B] (hAB : Function.Injective (algebraMap A B))
    (q : BranchAlgebra (algebraMap A B ∘ s) →ₐ[K] L)
    (hq : ∀ b : B, q (algebraMap B (BranchAlgebra (algebraMap A B ∘ s)) b) = algebraMap B L b)
    (hCompat : q.comp (branchAlgebraBaseChangeAlgHom (K := K) (B := B) s) = p)
    (hLocal :
      branchRegularRationalLattice (algebraMap A B ∘ s) q hq ⊓ E.restrictScalars B =
        (equationLogCotangent K B F (algebraMap A B ∘ t)).map
          (y • (KaehlerDifferential.map K K F L).restrictScalars B))
    (x : Ω[L⁄K]) :
    (∃ n : ℕ, r ^ n • x ∈ branchRegularRationalLattice s p hp ∧ r ^ n • x ∈ E.restrictScalars A) ↔
      ∃ n : ℕ, r ^ n • x ∈ (equationLogCotangent K A F t).map
        (y • (KaehlerDifferential.map K K F L).restrictScalars A) := by
  let h : Ω[F⁄K] →ₗ[B] Ω[L⁄K] := y • (KaehlerDifferential.map K K F L).restrictScalars B
  apply rationalCharacterLattice_denominator_iff r (branchRegularRationalLattice s p hp)
    (E.restrictScalars B) (equationLogCotangent K A F t) h _ x
  rw [branchRegularRationalLattice_away r hAB s p q hp hq hCompat,
    equationLogCotangent_localization K A B F t (Submonoid.powers r)]
  exact hLocal

set_option maxHeartbeats 7300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Once the regular and logarithmic character lattices agree on an
affine chart, the same equality holds on every principal restriction. -/
theorem branchCharacterRationalLattice_away {ι : Type*}
    (s : Fin 4 → A) (t : ι → A) (y : L) (E : Submodule F Ω[L⁄K])
    (p : BranchAlgebra s →ₐ[K] L)
    (hp : ∀ a : A, p (algebraMap A (BranchAlgebra s) a) = algebraMap A L a)
    (r : A) [IsLocalization.Away r B] (hAB : Function.Injective (algebraMap A B))
    (q : BranchAlgebra (algebraMap A B ∘ s) →ₐ[K] L)
    (hq : ∀ b : B, q (algebraMap B (BranchAlgebra (algebraMap A B ∘ s)) b) = algebraMap B L b)
    (hCompat : q.comp (branchAlgebraBaseChangeAlgHom (K := K) (B := B) s) = p)
    (hAffine :
      branchRegularRationalLattice s p hp ⊓ E.restrictScalars A =
        (equationLogCotangent K A F t).map
          (y • (KaehlerDifferential.map K K F L).restrictScalars A)) :
    branchRegularRationalLattice (algebraMap A B ∘ s) q hq ⊓ E.restrictScalars B =
      (equationLogCotangent K B F (algebraMap A B ∘ t)).map
        (y • (KaehlerDifferential.map K K F L).restrictScalars B) := by
  let h : Ω[F⁄K] →ₗ[B] Ω[L⁄K] := y • (KaehlerDifferential.map K K F L).restrictScalars B
  have he := congrArg (fun M : Submodule A Ω[L⁄K] => Submodule.span B (M : Set Ω[L⁄K])) hAffine
  change Submodule.span B
      ((branchRegularRationalLattice s p hp ⊓ (E.restrictScalars B).restrictScalars A : Submodule A Ω[L⁄K]) :
        Set Ω[L⁄K]) =
    Submodule.span B ((equationLogCotangent K A F t).map (h.restrictScalars A) : Set Ω[L⁄K]) at he
  rw [submodule_span_away_inf_restrictScalars r, submodule_span_map_restrictScalars,
    branchRegularRationalLattice_away r hAB s p q hp hq hCompat,
    equationLogCotangent_localization K A B F t (Submonoid.powers r)] at he
  exact he

end

end Uniruledness.AbelianCover
