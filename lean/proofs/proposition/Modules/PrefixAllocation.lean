import Mathlib
import Target

open Finset

namespace SearchSharpness

def prefixAllocation (N r : ℕ) (g : Fin (N+2)) : Option (Fin 2) :=
  if g.val = 0 then some 0 else if g.val ≤ r+1 then some 1 else none

theorem mem_bundle (X : Fin m → Option (Fin n)) (i : Fin n) (g : Fin m) :
    g ∈ partBundle X i ↔ X g = some i := by
  simp [partBundle]

theorem prefix_left (N r : ℕ) :
    partBundle (prefixAllocation N r) 0 = {0} := by
  ext g
  rw [mem_bundle, mem_singleton, prefixAllocation]
  by_cases h : g.val = 0
  · have he : g = 0 := Fin.ext h
    simp [he]
  · have he : g ≠ 0 := fun h' => h (by simp [h'])
    by_cases hg : g.val ≤ r+1 <;> simp [h, he, hg]

theorem prefix_right_mem (N r : ℕ) (g : Fin (N+2)) :
    g ∈ partBundle (prefixAllocation N r) 1 ↔ 0 < g.val ∧ g.val ≤ r+1 := by
  rw [mem_bundle, prefixAllocation]
  by_cases h : g.val = 0
  · simp [h]
  · by_cases hg : g.val ≤ r+1 <;> simp [h, hg, Nat.pos_of_ne_zero h]

def prefixEmbedding (N r : ℕ) (hr : r ≤ N) : Fin (r+1) ↪ Fin (N+2) where
  toFun g := ⟨g.val+1, by omega⟩
  inj' _ _ h := Fin.ext (by have he := congrArg Fin.val h; dsimp at he; omega)

theorem prefix_right_eq_map (N r : ℕ) (hr : r ≤ N) :
    partBundle (prefixAllocation N r) 1 = (univ : Finset (Fin (r+1))).map (prefixEmbedding N r hr) := by
  ext g
  rw [prefix_right_mem, mem_map]
  constructor
  · intro ⟨hpos,hmax⟩
    refine ⟨⟨g.val-1, by omega⟩, mem_univ _, Fin.ext ?_⟩
    change g.val-1+1 = g.val
    omega
  · rintro ⟨j, _, rfl⟩
    change 0 < j.val+1 ∧ j.val+1 ≤ r+1
    omega

theorem prefix_right_card (N r : ℕ) (hr : r ≤ N) :
    (partBundle (prefixAllocation N r) 1).card = r+1 := by
  rw [prefix_right_eq_map N r hr, card_map, card_univ, Fintype.card_fin]

theorem prefix_add (N r : ℕ) (hr : r < N) :
    let g : Fin (N+2) := ⟨r+2, by omega⟩
    prefixAllocation N r g = none ∧
      prefixAllocation N (r+1) = Function.update (prefixAllocation N r) g (some 1) := by
  dsimp
  refine ⟨by simp [prefixAllocation, show ¬r+2 ≤ r+1 by omega], ?_⟩
  funext g
  by_cases h : g.val = r+2
  · have hg : g = (⟨r+2, by omega⟩ : Fin (N+2)) := Fin.ext h
    rw [hg]
    simp [prefixAllocation]
  · have hg : g ≠ (⟨r+2, by omega⟩ : Fin (N+2)) := fun he => h (congrArg Fin.val he)
    rw [Function.update_of_ne hg]
    have he : g.val ≤ r+1+1 ↔ g.val ≤ r+1 := by omega
    simp [prefixAllocation, he]

theorem prefix_complete (N : ℕ) (g : Fin (N+2)) :
    prefixAllocation N N g ≠ none := by
  have h : g.val ≤ N+1 := by omega
  by_cases hg : g.val = 0 <;> simp [prefixAllocation, hg, h]

theorem bundle_update_removed {X : Fin m → Option (Fin n)} {i : Fin n} {g : Fin m}
    (o : Option (Fin n)) (ho : o ≠ some i) :
    partBundle (Function.update X g o) i = (partBundle X i).erase g := by
  ext x
  rw [mem_bundle, mem_erase, mem_bundle]
  by_cases hx : x = g
  · subst x
    simp [ho]
  · rw [Function.update_of_ne hx]
    simp [hx]

theorem bundle_update_added {X : Fin m → Option (Fin n)} (i : Fin n) (g : Fin m) :
    partBundle (Function.update X g (some i)) i = insert g (partBundle X i) := by
  ext x
  rw [mem_bundle, mem_insert, mem_bundle]
  by_cases hx : x = g
  · subst x
    simp
  · rw [Function.update_of_ne hx]
    simp [hx]

theorem bundle_update_other {X : Fin m → Option (Fin n)} {g : Fin m} {i : Fin n}
    {o : Option (Fin n)} (hX : X g ≠ some i) (ho : o ≠ some i) :
    partBundle (Function.update X g o) i = partBundle X i := by
  rw [bundle_update_removed o ho, erase_eq_of_notMem (fun hg => hX ((mem_bundle X i g).mp hg))]

theorem prefix_initial_right (N : ℕ) :
    partBundle (prefixAllocation N 0) 1 = {1} := by
  ext g
  rw [prefix_right_mem, mem_singleton]
  constructor
  · intro h
    apply Fin.ext
    change g.val = 1
    omega
  · rintro rfl
    norm_num

theorem prefix_initial_singletons (N : ℕ) : IsSingletonAllocation (prefixAllocation N 0) := by
  intro i
  fin_cases i <;> simp [prefix_left, prefix_initial_right]

theorem singleton_goods (v : Fin 2 → Fin m → ℝ) (X : Fin m → Option (Fin 2))
    (h : IsSingletonAllocation X) :
    ∃ g z : Fin m, g ≠ z ∧ partBundle X 0 = {g} ∧ partBundle X 1 = {z} ∧
      nashProduct v X = v 0 g * v 1 z := by
  obtain ⟨g,hg⟩ := card_eq_one.mp (h 0)
  obtain ⟨z,hz⟩ := card_eq_one.mp (h 1)
  have hg' := (mem_bundle X 0 g).mp (by rw [hg]; exact mem_singleton_self _)
  have hz' := (mem_bundle X 1 z).mp (by rw [hz]; exact mem_singleton_self _)
  have hne : g ≠ z := by
    rintro rfl
    simp [hg'] at hz'
  exact ⟨g,z,hne,hg,hz,by simp [nashProduct,Fin.prod_univ_two,hg,hz,goodsValue]⟩

end SearchSharpness
