import Uniruledness.AbelianCover.NestedSubmoduleQuotientLength

/-!
# Relative lengths in the lattice of submodules
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The length of a submodule modulo its intersection with another. -/
def submoduleIntervalLength (P Q : Submodule R M) : ℕ∞ :=
  Module.length R (Q ⧸ P.comap Q.subtype)

/-- A surjective linear map induces an isomorphism of the quotient
by the inverse image of a submodule with the quotient by that submodule. -/
def quotientComapEquivOfSurjective (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (Q : Submodule R N) : (M ⧸ Q.comap f) ≃ₗ[R] (N ⧸ Q) := by
  let g := (Q.comap f).mapQ Q f le_rfl
  have hg : Function.Injective g := by
    intro x y hxy
    obtain ⟨a,rfl⟩ := (Q.comap f).mkQ_surjective x
    obtain ⟨b,rfl⟩ := (Q.comap f).mkQ_surjective y
    apply (Submodule.Quotient.eq _).mpr
    have h := (Submodule.Quotient.eq Q).mp (show Submodule.Quotient.mk (f a) =
      Submodule.Quotient.mk (f b) from hxy)
    change f (a-b) ∈ Q
    rw [map_sub]
    exact h
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨b,rfl⟩ := Q.mkQ_surjective y
    obtain ⟨a,rfl⟩ := hf b
    exact ⟨(Q.comap f).mkQ a,rfl⟩
  exact LinearEquiv.ofBijective g ⟨hg,hs⟩

/-- Relative lengths are unchanged by a linear map when the lower
submodule is enlarged by the kernel of that map. -/
theorem submoduleIntervalLength_map (f : M →ₗ[R] N) (P Q : Submodule R M) :
    submoduleIntervalLength (P ⊔ f.ker) Q =
      submoduleIntervalLength (P.map f) (Q.map f) := by
  let G := Q.map f
  let H := P.map f
  let g : Q →ₗ[R] G := (f.comp Q.subtype).codRestrict G
    (fun x => Submodule.mem_map_of_mem x.property)
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x,hx,he⟩ := y.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  have hComap : (H.comap G.subtype).comap g = (P ⊔ f.ker).comap Q.subtype := by
    ext x
    change f x.val ∈ P.map f ↔ x.val ∈ P ⊔ f.ker
    exact Submodule.comap_map_eq f P ▸ Iff.rfl
  let E := quotientComapEquivOfSurjective g hg (H.comap G.subtype)
  change Module.length R (Q ⧸ (P ⊔ f.ker).comap Q.subtype) =
    Module.length R (G ⧸ H.comap G.subtype)
  rw [← hComap]
  exact E.length_eq

/-- Enlarging the two intersecting submodules to their sum does
not change the quotient length. -/
theorem submoduleIntervalLength_sup_right (P Q : Submodule R M) :
    submoduleIntervalLength P (P ⊔ Q) = submoduleIntervalLength P Q := by
  let f := P.mkQ
  have hKer : f.ker = P := Submodule.ker_mkQ _
  have hMap : Submodule.map f (⊥ : Submodule R M) = ⊥ := Submodule.map_bot _
  have hPMap : P.map f = ⊥ := by
    apply le_antisymm ?_ bot_le
    rintro _ ⟨x,hx,rfl⟩
    change Submodule.Quotient.mk x ∈ (⊥ : Submodule R (M ⧸ P))
    rw [Submodule.mem_bot]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx
  have h1 := submoduleIntervalLength_map f (⊥ : Submodule R M) (P ⊔ Q)
  have h2 := submoduleIntervalLength_map f (⊥ : Submodule R M) Q
  rw [hKer,bot_sup_eq,hMap,Submodule.map_sup,hPMap,bot_sup_eq] at h1
  rw [hKer,bot_sup_eq,hMap] at h2
  exact h1.trans h2.symm

/-- Intersecting the lower submodule with the upper one does not
change the relative length. -/
theorem submoduleIntervalLength_inf_right (P Q : Submodule R M) :
    submoduleIntervalLength (P ⊓ Q) Q = submoduleIntervalLength P Q := by
  unfold submoduleIntervalLength
  rw [Submodule.comap_inf]
  have h : Q.comap Q.subtype = ⊤ := top_unique (fun x _ => x.property)
  rw [h,inf_top_eq]

/-- Additivity of interval length for three nested submodules. -/
theorem submoduleIntervalLength_add (P Q T : Submodule R M)
    (hPQ : P ≤ Q) (hQT : Q ≤ T) :
    submoduleIntervalLength P T =
      submoduleIntervalLength P Q + submoduleIntervalLength Q T := by
  let P' := P.comap T.subtype
  let Q' := Q.comap T.subtype
  have h' : P' ≤ Q' := Submodule.comap_mono hPQ
  have h := nestedSubmodule_quotient_length P' Q' h'
  have hMap := submoduleIntervalLength_map T.subtype P' Q'
  rw [LinearMap.ker_eq_bot.mpr Subtype.val_injective,sup_bot_eq,
    Submodule.map_comap_subtype,Submodule.map_comap_subtype,
    inf_of_le_right (hPQ.trans hQT),inf_of_le_right hQT] at hMap
  change Module.length R (T ⧸ P') =
    Module.length R (Q' ⧸ P'.comap Q'.subtype) + Module.length R (T ⧸ Q') at h
  change submoduleIntervalLength P T =
    submoduleIntervalLength P' Q' + submoduleIntervalLength Q T at h
  rw [hMap] at h
  exact h

/-- When the lower submodule is zero, the interval length is the
ordinary length of the upper submodule. -/
theorem submoduleIntervalLength_bot (Q : Submodule R M) :
    submoduleIntervalLength (⊥ : Submodule R M) Q = Module.length R Q := by
  change Module.length R (Q ⧸ Q.subtype.ker) = Module.length R Q
  have h := (LinearMap.quotKerEquivOfSurjective (LinearMap.id : Q →ₗ[R] Q)
    (fun x => ⟨x,rfl⟩)).length_eq
  rw [LinearMap.ker_eq_bot.mpr Subtype.val_injective,← LinearMap.ker_id]
  exact h

/-- When the upper submodule is the full module, the interval length
is the ordinary quotient length. -/
theorem submoduleIntervalLength_top (P : Submodule R M) :
    submoduleIntervalLength P ⊤ = Module.length R (M ⧸ P) := by
  let E : (⊤ : Submodule R M) ≃ₗ[R] M := Submodule.topEquiv
  have hMap : Submodule.map E.toLinearMap (P.comap (⊤ : Submodule R M).subtype) = P := by
    change Submodule.map (⊤ : Submodule R M).subtype _ = _
    rw [Submodule.map_comap_subtype,top_inf_eq]
  exact (Submodule.Quotient.equiv _ _ E hMap).length_eq

end

end Uniruledness.AbelianCover
