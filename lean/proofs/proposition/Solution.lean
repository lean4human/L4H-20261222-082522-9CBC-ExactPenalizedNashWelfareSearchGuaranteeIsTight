import Target
import UntouchedWitness
import TouchedWitness

open Finset SearchSharpness

theorem SearchSharpness.untouched_violates (k : ℕ) (t α : ℝ) (hk : 1 ≤ k)
    (ht : 0 < t) (htk : (k+1 : ℝ)*t < 1)
    (hα : (k : ℝ)*t / (1-(k : ℝ)*t) < α) :
    ¬ IsApproxEFkX α k (untouchedValues k t) (prefixAllocation k k) := by
  let X := prefixAllocation k k
  let B := partBundle X 1
  let D := B.erase 1
  have hmem : (1 : Fin (k+2)) ∈ B := by
    change (1 : Fin (k+2)) ∈ partBundle (prefixAllocation k k) 1
    rw [prefix_right_mem]
    simp
  have hB : B.card = k+1 := prefix_right_card k k le_rfl
  have hD : D.card = min k B.card := by
    dsimp only [D]
    rw [card_erase_of_mem hmem, hB, Nat.add_sub_cancel, min_eq_left (by omega)]
  have hrest : B \ D = {1} := by
    ext g
    dsimp only [D]
    rw [mem_sdiff, mem_erase, mem_singleton]
    constructor
    · rintro ⟨hg, h⟩
      by_contra hne
      exact h ⟨hne,hg⟩
    · rintro rfl
      exact ⟨hmem, fun h => h.1 rfl⟩
  intro hfair
  have he := hfair 0 1 D (erase_subset _ _) hD
  change α * goodsValue (untouchedValues k t) 0 (B \ D) ≤
    goodsValue (untouchedValues k t) 0 (partBundle X 0) at he
  rw [hrest, untouched_value_left, goodsValue, sum_singleton] at he
  simp [untouchedValues] at he
  have hx : 0 < 1-(k : ℝ)*t := by nlinarith
  have hy : 0 < (k : ℝ)*t := mul_pos (by exact_mod_cast hk) ht
  have hand := (div_lt_iff₀ hx).mp hα
  have hf : α * ((1-(k : ℝ)*t)/((k : ℝ)*t)) = (α*(1-(k : ℝ)*t))/((k : ℝ)*t) := by ring
  rw [hf, div_le_iff₀ hy] at he
  linarith

theorem SearchSharpness.touched_violates (k t : ℕ) (γ α : ℝ) (hk : 1 ≤ k)
    (ht : 0 < t) (hγ : 1 < γ) (hα : 1/γ < α) :
    ¬ IsApproxEFkX α k (touchedValues k t γ) (prefixAllocation (k+t) (k+t)) := by
  let N := k+t
  let X := prefixAllocation N N
  let B := partBundle X 1
  let D := partBundle (prefixAllocation N (k-1)) 1
  let z : Fin (k+t+2) := ⟨k+t+1,by omega⟩
  have hs : D ⊆ B := by
    intro g hg
    change g ∈ partBundle (prefixAllocation N N) 1
    change g ∈ partBundle (prefixAllocation N (k-1)) 1 at hg
    rw [prefix_right_mem] at hg ⊢
    dsimp [N] at *
    omega
  have hcard : D.card = min k B.card := by
    change (partBundle (prefixAllocation N (k-1)) 1).card =
      min k (partBundle (prefixAllocation N N) 1).card
    rw [prefix_right_card _ _ (by dsimp [N]; omega), prefix_right_card _ _ le_rfl,
      show k-1+1=k by omega,min_eq_left (by dsimp [N]; omega)]
  have hrest : B \ D = insert z (middleGoods k t) := by
    ext g
    rw [mem_sdiff,mem_insert,mem_middleGoods]
    change (g ∈ partBundle (prefixAllocation N N) 1 ∧
      g ∉ partBundle (prefixAllocation N (k-1)) 1) ↔
        g = z ∨ k+1 ≤ g.val ∧ g.val ≤ k+t
    rw [prefix_right_mem,prefix_right_mem]
    have hz : g=z ↔ g.val=k+t+1 := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext (show g.val = z.val from h)⟩
    rw [hz]
    dsimp [N]
    omega
  have hznot : z ∉ middleGoods k t := by
    rw [mem_middleGoods]
    dsimp [z]
    omega
  have hvz : touchedValues k t γ 0 z = γ-1 := by
    have hz : z.val = k+t+1 := rfl
    simp [touchedValues,hz]
  intro hfair
  have he := hfair 0 1 D hs hcard
  change α * goodsValue (touchedValues k t γ) 0 (B \ D) ≤
    goodsValue (touchedValues k t γ) 0 (partBundle X 0) at he
  rw [hrest, touched_left_value, goodsValue, sum_insert hznot] at he
  change α * (touchedValues k t γ 0 z + goodsValue (touchedValues k t γ) 0 (middleGoods k t)) ≤
    (if (0 : Fin 2) = 0 then 1 else 0) at he
  rw [hvz,middle_value _ _ γ ht] at he
  have hlt := (div_lt_iff₀ (by linarith : 0 < γ)).mp hα
  simp at he
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  intro γ hγ hγ₂ k hk α hα
  by_cases htouched : 1/γ < α
  · obtain ⟨t,ht,hsize⟩ := touched_piece_size γ hγ
    let N := k+t
    let X := prefixAllocation N 0
    let A := prefixAllocation N N
    refine ⟨N+2,touchedValues k t γ,touched_nonneg k t γ hγ,X,X,A,
      touched_max_singleton k t γ hγ (penalty_lt_two γ hγ₂) hsize, ?_, .refl,
      touched_local k t γ hγ hsize,touched_ece_reachable k t γ hγ ht,
      prefix_complete N,touched_violates k t γ α hk ht hγ htouched⟩
    intro i
    fin_cases i
    · simp [X,N,touched_left_value]
    · simp [X,N,touched_right_value_j]
  · obtain ⟨t,ht,htk,hratio⟩ :=
      untouched_piece_size γ α k hγ hk hα (le_of_not_gt htouched)
    have hγpos : 0 < γ := by linarith
    have htpos : 0 < t := by
      have h : 1/γ < 1 := (div_lt_iff₀ hγpos).mpr (by simpa using hγ)
      linarith
    let X := prefixAllocation k 0
    let A := prefixAllocation k k
    refine ⟨k+2,untouchedValues k t,untouched_nonneg k t htpos htk,X,A,A,
      untouched_max_singleton k t hk htpos htk, ?_, untouched_reachable k γ t hγ ht,
      untouched_local k γ t hk hγ ht htk,.refl,prefix_complete k,
      untouched_violates k t α hk htpos htk hratio⟩
    intro i
    fin_cases i
    · simp [X,untouched_value_left]
    · have h0 := untouched_value_right k 0 (Nat.zero_le _) t
      simp [X,h0]
      nlinarith
