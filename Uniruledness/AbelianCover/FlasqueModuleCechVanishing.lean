import Uniruledness.AbelianCover.ModuleCechLifting

/-!
# First Čech vanishing for surjective module restriction maps
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

noncomputable section

variable {T : TopCat.{u}} {ι : Type*}

/-- Restriction of additive sections along an inclusion of opens. -/
abbrev additivePresheafRestrict (F : TopCat.Presheaf AddCommGrpCat.{u} T)
    {V W : Opens T} (h : V ≤ W) : F.obj (op W) ⟶ F.obj (op V) :=
  F.map (homOfLE h).op

/-- A section-valued one-cocycle is a difference of local sections. -/
def AdditivePresheafCechOneExact (U : ι → Opens T) (F : TopCat.Presheaf AddCommGrpCat.{u} T) : Prop :=
  ∀ b : ∀ i j, F.obj (op (U i ⊓ U j)),
    (∀ i j k,
      additivePresheafRestrict F (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (b i k) =
        (additivePresheafRestrict F inf_le_left (b i j) +
          additivePresheafRestrict F (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (b j k) :
            F.obj (op (U i ⊓ U j ⊓ U k)))) →
    ∃ a : ∀ i, F.obj (op (U i)), ∀ i j,
      b i j = additivePresheafRestrict F inf_le_right (a j) - additivePresheafRestrict F inf_le_left (a i)

variable (U : ι → Opens T) (F : TopCat.Sheaf AddCommGrpCat.{u} T)

private theorem res_comp {S V W : Opens T} (h : S ≤ V) (g : V ≤ W) (x : F.obj.obj (op W)) :
    additivePresheafRestrict F.obj h (additivePresheafRestrict F.obj g x) = additivePresheafRestrict F.obj (h.trans g) x := by
  change F.obj.map (homOfLE h).op (F.obj.map (homOfLE g).op x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem res_self {S : Opens T} (x : F.obj.obj (op S)) :
    additivePresheafRestrict F.obj (le_rfl : S ≤ S) x = x := by
  have h : (homOfLE (le_rfl : S ≤ S)).op = 𝟙 (op S) := Subsingleton.elim _ _
  change F.obj.map _ x = x
  rw [h]
  exact ConcreteCategory.congr_hom (F.obj.map_id (op S)) x

set_option maxHeartbeats 5800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A sheaf of modules with surjective restrictions has trivial first
Čech cohomology for a finite family of opens. The finite induction
extends a partial primitive from the union of the previous overlaps. -/
theorem additivePresheafCechOneExact_of_surjective_restrictions [Fintype ι]
    (hExt : ∀ {V W : Opens T} (h : V ≤ W), Function.Surjective (additivePresheafRestrict F.obj h)) :
    AdditivePresheafCechOneExact U F.obj := by
  classical
  intro b hb
  have hRestrict {W : Opens T} (i j k : ι) (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
      additivePresheafRestrict F.obj (le_inf hi hk) (b i k) =
        additivePresheafRestrict F.obj (le_inf hi hj) (b i j) + additivePresheafRestrict F.obj (le_inf hj hk) (b j k) := by
    have h := congrArg (fun x => additivePresheafRestrict F.obj (le_inf (le_inf hi hj) hk) x) (hb i j k)
    simpa only [map_add, res_comp] using h
  have hDiagonal (i : ι) : b i i = 0 := by
    have h := hRestrict i i i (W := U i ⊓ U i) inf_le_left inf_le_left inf_le_left
    simp only [res_self] at h
    exact (add_left_cancel ((add_zero (b i i)).trans h)).symm
  have hPartial (S : Finset ι) :
      ∃ a : ∀ i, F.obj.obj (op (U i)), ∀ i ∈ S, ∀ j ∈ S,
        b i j = additivePresheafRestrict F.obj inf_le_right (a j) - additivePresheafRestrict F.obj inf_le_left (a i) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨0, fun i hi => (Finset.notMem_empty i hi).elim⟩
    | insert p S hp ih =>
      obtain ⟨a, ha⟩ := ih
      let W (i : S) : Opens T := U i.val ⊓ U p
      let P := iSup W
      let y (i : S) : F.obj.obj (op (W i)) := b i.val p + additivePresheafRestrict F.obj inf_le_left (a i.val)
      have hY : TopCat.Presheaf.IsCompatible F.obj W y := by
        intro i j
        let Sij := W i ⊓ W j
        have hi : Sij ≤ U i.val := inf_le_left.trans inf_le_left
        have hj : Sij ≤ U j.val := inf_le_right.trans inf_le_left
        have hP : Sij ≤ U p := inf_le_left.trans inf_le_right
        have hB := hRestrict i.val j.val p hi hj hP
        have hA := congrArg (fun x => additivePresheafRestrict F.obj (le_inf hi hj) x) (ha i.val i.property j.val j.property)
        simp only [map_sub, res_comp] at hA
        change additivePresheafRestrict F.obj inf_le_left (y i) = additivePresheafRestrict F.obj inf_le_right (y j)
        simp only [y, map_add]
        have hRi := res_comp F (inf_le_left : Sij ≤ W i) (inf_le_left : W i ≤ U i.val) (a i.val)
        have hRj := res_comp F (inf_le_right : Sij ≤ W j) (inf_le_left : W j ≤ U j.val) (a j.val)
        rw [hRi, hRj]
        rw [show additivePresheafRestrict F.obj (inf_le_left : Sij ≤ W i) (b i.val p) =
          additivePresheafRestrict F.obj (le_inf hi hj) (b i.val j.val) + additivePresheafRestrict F.obj (inf_le_right : Sij ≤ W j) (b j.val p)
          from hB, hA]
        abel
      have hP : P ≤ U p := iSup_le fun _ => inf_le_right
      let ρ (i : S) : W i ⟶ P := homOfLE (le_iSup W i)
      obtain ⟨z, hz, _⟩ := F.existsUnique_gluing' W P ρ le_rfl y hY
      obtain ⟨v, hv⟩ := hExt hP z
      have hv' (i : ι) (hi : i ∈ S) :
          additivePresheafRestrict F.obj (inf_le_right : U i ⊓ U p ≤ U p) v = y ⟨i, hi⟩ := by
        have h := hz ⟨i, hi⟩
        change additivePresheafRestrict F.obj (le_iSup W ⟨i, hi⟩) z = y ⟨i, hi⟩ at h
        rw [← hv, res_comp] at h
        exact h
      have hvLeft (i : ι) (hi : i ∈ S) :
          b i p = additivePresheafRestrict F.obj inf_le_right v - additivePresheafRestrict F.obj inf_le_left (a i) := by
        rw [hv' i hi]
        exact (add_sub_cancel_right (b i p) _).symm
      have hvRight (i : ι) (hi : i ∈ S) :
          b p i = additivePresheafRestrict F.obj inf_le_right (a i) - additivePresheafRestrict F.obj inf_le_left v := by
        let Tpi := U p ⊓ U i
        let q : Tpi ≤ U i ⊓ U p := le_inf inf_le_right inf_le_left
        have h := congrArg (fun x => additivePresheafRestrict F.obj q x) (hvLeft i hi)
        simp only [map_sub, res_comp] at h
        have hOpp := hRestrict i p i (W := Tpi) inf_le_right inf_le_left inf_le_right
        rw [hDiagonal, map_zero, res_self] at hOpp
        have hsum : (additivePresheafRestrict F.obj inf_le_left v - additivePresheafRestrict F.obj inf_le_right (a i)) + b p i = 0 := by
          rw [← h]
          exact hOpp.symm
        exact (eq_neg_of_add_eq_zero_right hsum).trans (by abel)
      let a' (i : ι) : F.obj.obj (op (U i)) := if e : p = i then e ▸ v else a i
      refine ⟨a', ?_⟩
      intro i hi j hj
      by_cases hiEq : p = i
      · subst i
        by_cases hjEq : p = j
        · subst j
          rw [hDiagonal, sub_self]
        · have hjS := (Finset.mem_insert.mp hj).resolve_left (Ne.symm hjEq)
          simpa only [a', dif_pos rfl, dif_neg hjEq] using hvRight j hjS
      · have hiS := (Finset.mem_insert.mp hi).resolve_left (Ne.symm hiEq)
        by_cases hjEq : p = j
        · subst j
          simpa only [a', dif_pos rfl, dif_neg hiEq] using hvLeft i hiS
        · have hjS := (Finset.mem_insert.mp hj).resolve_left (Ne.symm hjEq)
          simpa only [a', dif_neg hiEq, dif_neg hjEq] using ha i hiS j hjS
  obtain ⟨a, ha⟩ := hPartial Finset.univ
  exact ⟨a, fun i j => ha i (Finset.mem_univ i) j (Finset.mem_univ j)⟩


/-- In particular, flasque modules have trivial first Čech cohomology. -/
theorem moduleCechOneExact_of_surjective_restrictions {X : Scheme.{u}}
    (U : ι → X.Opens) (M : X.Modules) [Fintype ι]
    (hExt : ∀ {V W : X.Opens} (h : V ≤ W), Function.Surjective (moduleRes M h)) :
    ModuleCechOneExact U M :=
  additivePresheafCechOneExact_of_surjective_restrictions U
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat (TopCat.of X)) hExt

end

end Uniruledness.AbelianCover
