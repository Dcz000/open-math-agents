import OMAStatements.S_opg_outward_reloid_of_composition_vs_composition_of_outward_reloids
open Set
open Filter

open OMA.S_opg_outward_reloid_of_composition_vs_composition_of_outward_reloids

def Z1 (X : Set ℕ) (Y : Set Unit) : Prop :=
  X.Infinite ∧ () ∈ Y

def Z2 (Y : Set Unit) (Z : Set ℕ) : Prop :=
  () ∈ Y ∧ Z.Infinite
lemma Z3 : IsFuncoid Z1 := by
  refine ⟨fun Y => ?_, fun X => ?_, fun X X' Y => ?_, fun X Y Y' => ?_⟩ <;>
    simp [Z1, infinite_union, or_and_right, and_or_left]
lemma Z4 : IsFuncoid Z2 := by
  refine ⟨fun Z => ?_, fun Y => ?_, fun Y Y' Z => ?_, fun Y Z Z' => ?_⟩ <;>
    simp [Z2, infinite_union, or_and_right, and_or_left]
lemma Z5 :
    map (fun n : ℕ => (n, ())) cofinite ≤ rldOut Z1 := by
  apply le_generate_iff.mpr
  intro K hK
  change {n : ℕ | (n, ()) ∈ K} ∈ cofinite
  rw [mem_cofinite]
  by_contra h
  let X : Set ℕ := {n : ℕ | (n, ()) ∈ K}ᶜ
  obtain ⟨⟨n, u⟩, hrect, hn⟩ := hK X univ ⟨h, mem_univ ()⟩
  cases u
  exact hrect.1 hn
lemma Z6 :
    map (fun n : ℕ => ((), n)) cofinite ≤ rldOut Z2 := by
  apply le_generate_iff.mpr
  intro K hK
  change {n : ℕ | ((), n) ∈ K} ∈ cofinite
  rw [mem_cofinite]
  by_contra h
  let Z : Set ℕ := {n : ℕ | ((), n) ∈ K}ᶜ
  obtain ⟨⟨u, n⟩, hrect, hn⟩ := hK univ Z ⟨mem_univ (), h⟩
  cases u
  exact hrect.2 hn
lemma Z7 :
    (cofinite : Filter ℕ) ×ˢ (cofinite : Filter ℕ) ≤
      rldComp (rldOut Z2) (rldOut Z1) := by
  apply le_generate_iff.mpr
  rintro K ⟨F, hF, G, hG, rfl⟩
  have hX : {n : ℕ | (n, ()) ∈ F} ∈ cofinite := Z5 hF
  have hZ : {n : ℕ | ((), n) ∈ G} ∈ cofinite := Z6 hG
  exact mem_of_superset (prod_mem_prod hX hZ) fun _ hp =>
    ⟨(), hp.1, hp.2⟩

def Z8 : Set (ℕ × ℕ) := {p | p.1 ≠ p.2}
lemma Z9 : Z8 ∈ rldOut (fcdComp Z2 Z1) := by
  apply mem_generate_of_mem
  intro X Z h
  have hX : X.Infinite :=
    ((h ∅).resolve_right (by simp [Z2])).1
  have hZ : Z.Infinite :=
    ((h univ).resolve_left (by simp [Z1])).2
  obtain ⟨x, hx⟩ := hX.nonempty
  obtain ⟨z, hz, hzx⟩ : ∃ z ∈ Z, z ∉ ({x} : Set ℕ) := by
    by_contra hn
    apply hZ
    apply (finite_singleton x).subset
    intro z hz
    by_contra hz'
    exact hn ⟨z, hz, hz'⟩
  exact ⟨(x, z), ⟨hx, hz⟩, Ne.symm (by simpa using hzx)⟩
lemma Z10 :
    Z8 ∉ (cofinite : Filter ℕ) ×ˢ (cofinite : Filter ℕ) := by
  intro h
  obtain ⟨X, hX, Z, hZ, hsub⟩ := mem_prod_iff.mp h
  obtain ⟨n, hn⟩ := Filter.nonempty_of_mem (inter_mem hX hZ)
  exact hsub (show (n, n) ∈ X ×ˢ Z from ⟨hn.1, hn.2⟩) rfl

theorem OMA.disproof :
    ¬ (type_of% @OMA.S_opg_outward_reloid_of_composition_vs_composition_of_outward_reloids.main) := by
  intro h
  exact Z10
    (Z7 ((h ℕ Unit ℕ Z1 Z2 Z3 Z4) Z9))
