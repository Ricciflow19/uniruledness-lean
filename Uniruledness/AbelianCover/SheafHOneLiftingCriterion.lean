import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

/-!
# A degree-one sheaf cohomology criterion using global section lifts
-/

namespace Uniruledness.AbelianCover

open CategoryTheory CategoryTheory.Abelian Opposite

universe u v w w'

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]

private theorem additiveComposite_eq_zero_apply {A B D : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] (f : A →+ B) (g : B →+ D)
    (h : AddCommGrpCat.ofHom f ≫ AddCommGrpCat.ofHom g = 0) (x : A) : g (f x) = 0 :=
  congrArg (fun k : AddCommGrpCat.of A ⟶ AddCommGrpCat.of D => k.hom x) h

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In a short exact sequence with acyclic middle term in degree one, the
first cohomology of the kernel vanishes precisely when global sections lift. -/
theorem sheafHOne_subsingleton_iff_globalSection_lifts
    {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : S.ShortExact)
    [Subsingleton (Sheaf.H S.X₂ 1)] {T : C} (hT : Limits.IsTerminal T) :
    Subsingleton (Sheaf.H S.X₁ 1) ↔ Function.Surjective (S.g.hom.app (op T)) := by
  constructor
  · intro h z
    letI := h
    exact Sheaf.H.longSequence_equiv₀_exact₃ hS hT z (Subsingleton.elim _ _)
  · intro h
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨a, ha⟩ := Sheaf.H.longSequence_exact₁ hS x (Subsingleton.elim _ _) (n₀ := 0) rfl
    obtain ⟨b, hb⟩ := h (Sheaf.H.equiv₀ S.X₃ hT a)
    let b₀ := (Sheaf.H.equiv₀ S.X₂ hT).symm b
    have hb₀ : Sheaf.H.map S.g 0 b₀ = a := by
      dsimp only [b₀]
      rw [Sheaf.H.equiv₀_symm_naturality hT S.g, hb, AddEquiv.symm_apply_apply]
    have hComp : AddCommGrpCat.ofHom (Sheaf.H.map S.g 0) ≫
        AddCommGrpCat.ofHom (Sheaf.H.δ hS 0 1 rfl) = 0 :=
      (Sheaf.H.longSequence_exact hS 0 1 rfl).zero 1
    have hz : Sheaf.H.δ hS 0 1 rfl (Sheaf.H.map S.g 0 b₀) = 0 :=
      additiveComposite_eq_zero_apply (Sheaf.H.map S.g 0) (Sheaf.H.δ hS 0 1 rfl) hComp b₀
    rwa [hb₀, ha] at hz

end Uniruledness.AbelianCover
