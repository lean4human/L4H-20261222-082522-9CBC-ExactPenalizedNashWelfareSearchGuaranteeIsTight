import Mathlib
import PrefixAllocation
import SharpnessParameters

open Finset

namespace SearchSharpness

noncomputable def untouchedValues (k : ℕ) (t : ℝ) (i : Fin 2) (g : Fin (k+2)) : ℝ :=
  let x := 1-(k : ℝ)*t
  if i = 0 then
    if g.val = 0 then 1 else if g.val = 1 then x/(1-x) else 0
  else
    if g.val = 0 then 0 else if g.val = 1 then x else t

theorem untouched_nonneg (k : ℕ) (t : ℝ) (ht : 0 < t) (hkt : (k+1 : ℝ)*t < 1)
    (i : Fin 2) (g : Fin (k+2)) : 0 ≤ untouchedValues k t i g := by
  have hx : 0 ≤ 1-(k : ℝ)*t := by nlinarith
  have hd : 0 ≤ 1-(1-(k : ℝ)*t) := by nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) ht.le]
  unfold untouchedValues
  split
  · split <;> try norm_num
    split
    · exact div_nonneg hx (by linarith)
    · norm_num
  · split <;> try norm_num
    split
    · exact hx
    · exact ht.le

theorem untouched_value_left (k r : ℕ) (t : ℝ) (i : Fin 2) :
    goodsValue (untouchedValues k t) i (partBundle (prefixAllocation k r) 0) =
      if i = 0 then 1 else 0 := by
  rw [prefix_left]
  simp [goodsValue, untouchedValues]

theorem untouched_value_right (k r : ℕ) (hr : r ≤ k) (t : ℝ) :
    goodsValue (untouchedValues k t) 1 (partBundle (prefixAllocation k r) 1) =
      (1-(k : ℝ)*t)+(r : ℝ)*t := by
  rw [prefix_right_eq_map k r hr, goodsValue, sum_map, Fin.sum_univ_succ]
  have h (i : Fin r) : untouchedValues k t 1 (prefixEmbedding k r hr i.succ) = t := by
    have he : (prefixEmbedding k r hr i.succ).val = i.val+1+1 := rfl
    simp [untouchedValues, he]
  simp_rw [h]
  have hzero : (prefixEmbedding k r hr 0).val = 1 := rfl
  have hu : untouchedValues k t 1 (prefixEmbedding k r hr 0) = 1-(k : ℝ)*t := by
    simp [untouchedValues,hzero]
  rw [hu]
  simp [nsmul_eq_mul]

theorem untouched_penalty_prefix (k r : ℕ) (hr : r ≤ k) (γ t : ℝ) :
    penalizedNashWelfare γ (untouchedValues k t) (prefixAllocation k r) =
      ((1-(k : ℝ)*t)+(r : ℝ)*t)/γ^r := by
  rw [penalizedNashWelfare, Fin.prod_univ_two, untouched_value_left, untouched_value_right _ _ hr,
    prefix_right_card _ _ hr, prefix_left]
  simp

theorem untouched_step_positive (k r : ℕ) (hr : r < k) (γ t : ℝ) (hγ : 1 < γ)
    (ht : 1-1/γ < t) :
    IsImprovingStep γ (untouchedValues k t) (prefixAllocation k r) (prefixAllocation k (r+1)) := by
  have hg : 0 < γ := by linarith
  have htpos : 0 < t := lt_trans (by
    have h1 : 1/γ < 1 := (div_lt_iff₀ hg).mpr (by simpa using hγ)
    linarith) ht
  obtain ⟨hnone,hupdate⟩ := prefix_add k r hr
  refine ⟨Or.inl ⟨1,⟨r+2,by omega⟩,hnone,hupdate⟩, ?_⟩
  rw [untouched_penalty_prefix _ _ hr.le, untouched_penalty_prefix _ _ hr, pow_succ]
  have hpow : 0 < γ^r := pow_pos hg _
  rw [mul_comm (γ^r) γ, ← div_div, div_lt_div_iff_of_pos_right hpow,
    lt_div_iff₀ hg]
  have hCast : ((r+1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hr
  have hp := (lt_div_iff₀ hg).mp (show 1-t < 1/γ by linarith)
  rw [Nat.cast_succ]
  have he : 1-(k : ℝ)*t+(r : ℝ)*t ≤ 1-t := by
    have hcast : (r : ℝ)+1 ≤ k := by exact_mod_cast hr
    nlinarith [mul_le_mul_of_nonneg_right hcast htpos.le]
  have hn := mul_le_mul_of_nonneg_right he (show 0 ≤ γ-1 by linarith)
  nlinarith

theorem untouched_reachable (k : ℕ) (γ t : ℝ) (hγ : 1 < γ) (ht : 1-1/γ < t) :
    Relation.ReflTransGen (IsImprovingStep γ (untouchedValues k t))
      (prefixAllocation k 0) (prefixAllocation k k) := by
  have h (r : ℕ) (hr : r ≤ k) :
      Relation.ReflTransGen (IsImprovingStep γ (untouchedValues k t))
        (prefixAllocation k 0) (prefixAllocation k r) := by
    induction r with
    | zero => exact Relation.ReflTransGen.refl
    | succ r ih => exact (ih (by omega)).tail (untouched_step_positive k r (by omega) γ t hγ ht)
  exact h k le_rfl

theorem untouched_max_singleton (k : ℕ) (t : ℝ) (hk : 1 ≤ k) (ht : 0 < t)
    (htk : (k+1 : ℝ)*t < 1) :
    IsMaxNashSingleton (untouchedValues k t) (prefixAllocation k 0) := by
  refine ⟨prefix_initial_singletons k, ?_⟩
  intro Y hY
  obtain ⟨g,z,hne,_,_,hprod⟩ := singleton_goods _ Y hY
  have hK : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hx : 0 < 1-(k : ℝ)*t := by nlinarith
  have ht_le : t ≤ 1-(k : ℝ)*t := by nlinarith
  have hd : 0 < (k : ℝ)*t := mul_pos (by linarith) ht
  have hratio : ((1-(k : ℝ)*t)/((k : ℝ)*t))*t ≤ 1-(k : ℝ)*t := by
    calc
      _ = ((1-(k : ℝ)*t)/(k : ℝ)) := by field_simp
      _ ≤ _ := (div_le_iff₀ (by linarith : 0 < (k : ℝ))).mpr (by nlinarith)
  rw [hprod]
  have hinitial :
      nashProduct (untouchedValues k t) (prefixAllocation k 0) = 1-(k : ℝ)*t := by
    simp [nashProduct, Fin.prod_univ_two, prefix_left, prefix_initial_right, goodsValue,
      untouchedValues]
  rw [hinitial]
  cases em (z.val=0) with
  | inl hz => simpa [untouchedValues,hz] using hx.le
  | inr hz =>
    cases em (g.val=0) with
    | inl hg =>
      by_cases h : z.val=1
      · simp [untouchedValues,hg,h]
      · simpa [untouchedValues,hg,hz,h] using ht_le
    | inr hg =>
      by_cases h : g.val=1
      · have hz1 : z.val ≠ 1 := fun h' => hne (Fin.ext (h.trans h'.symm))
        simpa [untouchedValues,hg,h,hz,hz1] using hratio
      · simpa [untouchedValues,hg,h] using hx.le

theorem untouched_right_total (k : ℕ) (t : ℝ) :
    goodsValue (untouchedValues k t) 1 (partBundle (prefixAllocation k k) 1) = 1 := by
  rw [untouched_value_right _ _ le_rfl]
  ring

theorem untouched_last_cost (k : ℕ) (t : ℝ) (hkt : (k+1 : ℝ)*t < 1)
    (g : Fin (k+2)) (hg : g ∈ partBundle (prefixAllocation k k) 1) :
    t ≤ untouchedValues k t 1 g := by
  have hpos := (prefix_right_mem k k g).mp hg |>.1
  by_cases hg1 : g.val = 1
  · simp [untouchedValues,hg1]
    nlinarith
  · simp [untouchedValues,hpos.ne',hg1]

theorem untouched_erased_value (k : ℕ) (t : ℝ) (g : Fin (k+2))
    (hg : g ∈ partBundle (prefixAllocation k k) 1) :
    goodsValue (untouchedValues k t) 1 ((partBundle (prefixAllocation k k) 1).erase g) =
      1-untouchedValues k t 1 g := by
  have he := sum_erase_add (partBundle (prefixAllocation k k) 1) (untouchedValues k t 1) hg
  change goodsValue _ 1 ((partBundle (prefixAllocation k k) 1).erase g) + untouchedValues k t 1 g =
    goodsValue _ 1 (partBundle (prefixAllocation k k) 1) at he
  rw [untouched_right_total] at he
  linarith

theorem untouched_local (k : ℕ) (γ t : ℝ) (hk : 1 ≤ k) (hγ : 1 < γ)
    (ht : 1-1/γ < t) (hkt : (k+1 : ℝ)*t < 1) :
    IsLocalOptimum γ (untouchedValues k t) (prefixAllocation k k) := by
  let X := prefixAllocation k k
  let v := untouchedValues k t
  have hg0 : 0 < γ := by linarith
  have hx : penalizedNashWelfare γ v X = 1/γ^k := by
    dsimp [X,v]
    rw [untouched_penalty_prefix _ _ le_rfl]
    ring
  have hK : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have htpos : 0 < t := by
    have h : 1/γ < 1 := (div_lt_iff₀ hg0).mpr (by simpa using hγ)
    linarith
  have hcostpos : 0 < (k : ℝ)*t := mul_pos (by linarith) htpos
  have hleft (g : Fin (k+2)) (hg : X g = some 1) : g ∉ partBundle X 0 :=
    fun hm => by have h := (mem_bundle X 0 g).mp hm; rw [hg] at h; contradiction
  have hkpow : γ^k = γ^(k-1)*γ := by
    nth_rw 1 [show k = (k-1)+1 by omega]
    rw [pow_succ]
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · simp [untouched_value_left]
    · simp [untouched_right_total]
  · intro Y h
    rcases h with ⟨hop, himp⟩
    rw [hx] at himp
    rcases hop with ⟨i,g,hnone,rfl⟩ | ⟨j,g,hown,hcard,rfl⟩ |
      ⟨j,i,g,hij,hown,hcard,rfl⟩
    · exact prefix_complete k g hnone
    · have hj : j = 1 := by
        fin_cases j
        · simp [prefix_left] at hcard
        · rfl
      subst j
      have hg := (mem_bundle X 1 g).mpr hown
      have he0 := bundle_update_other (i := (0 : Fin 2)) (o := none)
        (fun he => hleft g hown ((mem_bundle X 0 g).mpr he)) (by decide)
      have he1 := bundle_update_removed none (show (none : Option (Fin 2)) ≠ some 1 by decide) (X := X) (g := g)
      rw [penalizedNashWelfare, Fin.prod_univ_two, he0, he1,
        card_erase_of_mem hg, show (partBundle X 1).card = k+1 from prefix_right_card _ _ le_rfl] at himp
      dsimp [v,X] at himp
      rw [untouched_value_left, untouched_erased_value _ _ _ hg, prefix_left] at himp
      simp at himp
      rw [hkpow, mul_comm (γ^(k-1)) γ, ← one_div, ← div_div, div_lt_div_iff_of_pos_right (pow_pos hg0 _)] at himp
      have hc := untouched_last_cost k t hkt g hg
      linarith
    · have hj : j = 1 := by
        fin_cases j
        · simp [prefix_left] at hcard
        · rfl
      subst j
      have hi : i = 0 := by fin_cases i <;> simp_all
      subst i
      have hg := (mem_bundle X 1 g).mpr hown
      have hnot := hleft g hown
      have he0 := bundle_update_added (0 : Fin 2) g (X := X)
      have he1 := bundle_update_removed (some (0 : Fin 2))
        (show some (0 : Fin 2) ≠ some 1 by decide) (X := X) (g := g)
      rw [penalizedNashWelfare, Fin.prod_univ_two, he0, he1, card_insert_of_notMem hnot,
        card_erase_of_mem hg, show (partBundle X 1).card = k+1 from prefix_right_card _ _ le_rfl] at himp
      have hvalue : goodsValue v 0 (insert g (partBundle X 0)) = v 0 g + 1 := by
        rw [goodsValue, sum_insert hnot]
        change v 0 g + goodsValue v 0 (partBundle X 0) = _
        simp [v,X,untouched_value_left]
      rw [hvalue] at himp
      dsimp [v,X] at himp
      rw [untouched_erased_value _ _ _ hg, prefix_left] at himp
      simp only [card_singleton, pow_one] at himp
      rw [div_mul_div_comm, mul_comm γ (γ^(k-1)), ← hkpow, div_lt_div_iff_of_pos_right (pow_pos hg0 _)] at himp
      have hpos := (prefix_right_mem k k g).mp hg |>.1
      by_cases he : g.val = 1
      · simp [untouchedValues, he] at himp
        have heq : ((1-(k : ℝ)*t)/((k : ℝ)*t)+1)*((k : ℝ)*t) = 1 := by field_simp; ring
        linarith
      · simp [untouchedValues,hpos.ne',he] at himp
        linarith

end SearchSharpness
