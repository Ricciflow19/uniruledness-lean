import Mathlib.Topology.Connected.Clopen

/-! A connected region covered by two open flow parts and
disjoint limit basins cannot be separated by assigning
each basin wholly to one of the two parts. -/

namespace Uniruledness.AbelianCover

open Function Set Topology

variable {X Q : Type*} [TopologicalSpace X]

/-- If adding a limit basin to either open part preserves
openness whenever all its exits go into that part, a
connected cover spanning both parts has a basin whose
exits meet both. -/
theorem exists_basin_with_exits_in_both_open_parts
    {K A B : Set X} (hK : IsPreconnected K)
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hKA : (K ∩ A).Nonempty) (hKB : (K ∩ B).Nonempty)
    (P E : Q → Set X)
    (hPA : ∀ q, Disjoint (P q) A) (hPB : ∀ q, Disjoint (P q) B)
    (hPP : Pairwise (Disjoint on P))
    (hCover : K ⊆ A ∪ B ∪ ⋃ q, P q)
    (hENonempty : ∀ q, (E q).Nonempty) (hE : ∀ q, E q ⊆ A ∪ B)
    (hOpenA : ∀ q, E q ⊆ A → IsOpen (A ∪ P q))
    (hOpenB : ∀ q, E q ⊆ B → IsOpen (B ∪ P q)) :
    ∃ q, (E q ∩ A).Nonempty ∧ (E q ∩ B).Nonempty := by
  classical
  by_contra! h
  have hSide (q : Q) : E q ⊆ A ∨ E q ⊆ B := by
    by_cases hA' : E q ⊆ A
    · exact Or.inl hA'
    · right
      intro x hx
      rcases hE q hx with hxA | hxB
      · have hNB := h q ⟨x, hx, hxA⟩
        exact (hA' (fun y hy => (hE q hy).resolve_right (fun hyB => notMem_empty y (hNB ▸ (show y ∈ E q ∩ B from ⟨hy, hyB⟩))))).elim
      · exact hxB
  let L (S : Set X) := S ∪ ⋃ q : {q : Q // E q ⊆ S}, S ∪ P q.val
  have hL (S : Set X) (hS : IsOpen S)
      (hOpen : ∀ q, E q ⊆ S → IsOpen (S ∪ P q)) : IsOpen (L S) :=
    hS.union (isOpen_iUnion fun q => hOpen q.val q.property)
  have hMem (S : Set X) (x : X) : x ∈ L S ↔ x ∈ S ∨ ∃ q, E q ⊆ S ∧ x ∈ P q := by
    simp only [L, mem_union, mem_iUnion, Subtype.exists]
    aesop
  have hDis : Disjoint (L A) (L B) := by
    apply disjoint_left.mpr
    intro x hxA hxB
    rcases (hMem A x).mp hxA with hxa | ⟨q, hq, hxq⟩
    · rcases (hMem B x).mp hxB with hxb | ⟨q, _, hxq⟩
      · exact disjoint_left.mp hAB hxa hxb
      · exact disjoint_left.mp (hPA q) hxq hxa
    · rcases (hMem B x).mp hxB with hxb | ⟨s, hs, hxs⟩
      · exact disjoint_left.mp (hPB q) hxq hxb
      · by_cases he : q = s
        · subst s
          obtain ⟨y, hy⟩ := hENonempty q
          exact disjoint_left.mp hAB (hq hy) (hs hy)
        · exact disjoint_left.mp (hPP he) hxq hxs
  have hUnion : K ⊆ L A ∪ L B := by
    intro x hx
    rcases hCover hx with (hxa | hxb) | hxp
    · exact Or.inl (Or.inl hxa)
    · exact Or.inr (Or.inl hxb)
    · obtain ⟨q, hq⟩ := mem_iUnion.mp hxp
      rcases hSide q with hs | hs
      · exact Or.inl ((hMem A x).mpr (Or.inr ⟨q, hs, hq⟩))
      · exact Or.inr ((hMem B x).mpr (Or.inr ⟨q, hs, hq⟩))
  obtain ⟨a, haK, haA⟩ := hKA
  obtain ⟨b, hbK, hbB⟩ := hKB
  have hIncl := hK.subset_left_of_subset_union (hL A hA hOpenA) (hL B hB hOpenB)
    hDis hUnion ⟨a, haK, Or.inl haA⟩
  exact disjoint_left.mp hDis (hIncl hbK) (Or.inl hbB)

end Uniruledness.AbelianCover
