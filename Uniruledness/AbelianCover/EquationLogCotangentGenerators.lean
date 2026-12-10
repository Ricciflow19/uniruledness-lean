import Uniruledness.AbelianCover.LogCotangentEquationUnits

/-!
# The regular and logarithmic generators of the local branch module
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential

universe u

noncomputable section

variable (K A L : Type u) [CommRing K] [CommRing A] [IsDomain A] [Field L]
variable [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
variable {ι : Type*} (s : ι → A)

/-- A regular form in the equation-generated logarithmic module. -/
def equationLogCotangentRegular : Ω[A⁄K] →ₗ[A] equationLogCotangent K A L s :=
  (KaehlerDifferential.map K K A L).codRestrict (equationLogCotangent K A L s) (fun x => by
    have h : (KaehlerDifferential.map K K A L).range ≤ equationLogCotangent K A L s := le_sup_left
    exact h ⟨x, rfl⟩)

/-- The logarithmic generator corresponding to one of the branch equations. -/
def equationLogCotangentGenerator (i : ι) : equationLogCotangent K A L s :=
  ⟨equationDLog K A L (s i), by
    have h : Submodule.span A (Set.range (fun i => equationDLog K A L (s i))) ≤ equationLogCotangent K A L s :=
      le_sup_right
    exact h (Submodule.subset_span ⟨i, rfl⟩)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Maps on the logarithmic module are determined by regular forms and
the individual logarithmic generators. -/
theorem equationLogCotangent_hom_ext {V : Type*} [AddCommGroup V] [Module A V]
    {f g : equationLogCotangent K A L s →ₗ[A] V}
    (hRegular : ∀ x, f (equationLogCotangentRegular K A L s x) = g (equationLogCotangentRegular K A L s x))
    (hLog : ∀ i, f (equationLogCotangentGenerator K A L s i) = g (equationLogCotangentGenerator K A L s i)) :
    f = g := by
  let M := equationLogCotangent K A L s
  let d := f - g
  let W := d.ker.map M.subtype
  have hRegular' : (KaehlerDifferential.map K K A L).range ≤ W := by
    rintro _ ⟨x, rfl⟩
    exact ⟨equationLogCotangentRegular K A L s x, sub_eq_zero.mpr (hRegular x), rfl⟩
  have hLog' : Submodule.span A (Set.range (fun i => equationDLog K A L (s i))) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨equationLogCotangentGenerator K A L s i, sub_eq_zero.mpr (hLog i), rfl⟩
  have hM : M ≤ W := sup_le hRegular' hLog'
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy, hxy⟩ := hM x.property
  have he : y = x := Subtype.ext hxy
  subst y
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp hy)

end

end Uniruledness.AbelianCover
