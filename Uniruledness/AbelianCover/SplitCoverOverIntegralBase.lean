import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.ResidueField
import Uniruledness.AbelianCover.SplitCoverAssembly
import Uniruledness.AbelianCover.SplitCoverGlueSections

/-!
# A Zariski-locally split cover of an integral scheme is split
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

universe u

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a separated cover over a reduced base, label the local sheets by
the lifts of one common dominant point and glue the corresponding sections. -/
theorem splitCover_of_commonDominantPoint {X Y W : Scheme.{u}} [IsReduced X] [Unique W]
    (p : Y ⟶ X) [IsSeparated p] (I : Type u) (C : X.OpenCover)
    (d : W ⟶ X) [IsDominant d] (di : ∀ i : C.I₀, W ⟶ C.X i)
    (hdi : ∀ i, di i ≫ C.f i = d)
    (e : ∀ i : C.I₀, pullback (C.f i) p ≅ ∐ fun _ : I => C.X i)
    (he : ∀ i : C.I₀, ∀ a : I, Sigma.ι _ a ≫ (e i).inv ≫ pullback.fst (C.f i) p = 𝟙 (C.X i)) :
    ∃ E : Y ≅ ∐ fun _ : I => X, ∀ a : I, Sigma.ι _ a ≫ E.inv ≫ p = 𝟙 X := by
  classical
  let i₀ := C.idx (d default)
  let G := {a : W ⟶ Y // a ≫ p = d}
  let L (i : C.I₀) : I ≃ G :=
    Equiv.ofBijective _ (splitCoverGenericLifts_bijective (e i) (he i) d (di i) (hdi i))
  let ε (i : C.I₀) : I ≃ I := (L i₀).trans (L i).symm
  have hMatch (a : I) (i : C.I₀) : di i ≫ splitCoverChartSheet (e i) (ε i a) = (L i₀ a).val :=
    congrArg Subtype.val ((L i).apply_symm_apply (L i₀ a))
  have hGlued (a : I) : ∃ t : X ⟶ Y, t ≫ p = 𝟙 X ∧
      ∀ i : C.I₀, C.f i ≫ t = splitCoverChartSheet (e i) (ε i a) :=
    (glueSections_of_dominant p C d di hdi (fun i => splitCoverChartSheet (e i) (ε i a))
      (fun i => splitCoverChartSheet_comp (e i) (he i) _) (L i₀ a).val (hMatch a)).exists
  choose s hs using hGlued
  exact splitCover_of_glued_sheets p I C e he s (fun a => (hs a).1) ε (fun i a => (hs a).2 i)

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A separated morphism that splits on a Zariski open cover of an
integral base splits globally. -/
theorem splitCover_of_integral_openCover {X Y : Scheme.{u}} [IsIntegral X]
    (p : Y ⟶ X) [IsSeparated p] (I : Type u) (C : X.OpenCover)
    (hn : ∀ i : C.I₀, Nonempty (C.X i))
    (e : ∀ i : C.I₀, pullback (C.f i) p ≅ ∐ fun _ : I => C.X i)
    (he : ∀ i : C.I₀, ∀ a : I, Sigma.ι _ a ≫ (e i).inv ≫ pullback.fst (C.f i) p = 𝟙 (C.X i)) :
    ∃ E : Y ≅ ∐ fun _ : I => X, ∀ a : I, Sigma.ι _ a ≫ E.inv ≫ p = 𝟙 X := by
  let x := genericPoint X
  let d := X.fromSpecResidueField x
  have hx (w : Spec (X.residueField x)) : d w = x := Scheme.fromSpecResidueField_apply _ _ _
  have hRange : Set.range d = {x} := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact hx w
    · intro hy
      exact ⟨default, (hx _).trans hy.symm⟩
  let _ : IsDominant d := by
    rw [isDominant_iff, denseRange_iff_closure_range, hRange]
    exact (genericPoint_spec X).def
  have hU (i : C.I₀) : Set.range d ⊆ Set.range (C.f i) := by
    rw [hRange, Set.singleton_subset_iff]
    change x ∈ (C.f i).opensRange
    have hne : ((C.f i).opensRange : Set X).Nonempty := by
      obtain ⟨z⟩ := hn i
      exact ⟨C.f i z, z, rfl⟩
    exact ((genericPoint_spec X).mem_open_set_iff (C.f i).opensRange.isOpen).mpr (by simpa using hne)
  let di (i : C.I₀) := IsOpenImmersion.lift (C.f i) d (hU i)
  exact splitCover_of_commonDominantPoint p I C d di
    (fun i => IsOpenImmersion.lift_fac (C.f i) d (hU i)) e he

end Uniruledness.AbelianCover
