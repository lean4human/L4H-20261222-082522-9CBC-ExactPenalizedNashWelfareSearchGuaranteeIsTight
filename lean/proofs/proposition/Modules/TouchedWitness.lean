import Mathlib
import PrefixAllocation
import SharpnessParameters

open Finset

namespace SearchSharpness

noncomputable def touchedValues (k t : ℕ) (γ : ℝ) (i : Fin 2) (g : Fin (k+t+2)) : ℝ :=
  if i = 0 then
    if g.val = 0 then 1 else
    if g.val = k+t+1 then γ-1 else
    if k+1 ≤ g.val then 1/(t : ℝ) else 0
  else
    if g.val = 1 then 1 else 0

theorem touched_nonneg (k t : ℕ) (γ : ℝ) (hγ : 1 < γ) (i : Fin 2) (g : Fin (k+t+2)) :
    0 ≤ touchedValues k t γ i g := by
  have hinv : 0 ≤ 1 / (t : ℝ) := by positivity
  unfold touchedValues
  split_ifs <;> positivity

theorem touched_le_one (k t : ℕ) (γ : ℝ) (hγ : γ < 2) (ht : 1/(t : ℝ) ≤ γ-1)
    (i : Fin 2) (g : Fin (k+t+2)) : touchedValues k t γ i g ≤ 1 := by
  unfold touchedValues
  split_ifs <;> linarith

theorem touched_values00 (k t : ℕ) (γ : ℝ) : touchedValues k t γ 0 0 = 1 := by
  simp [touchedValues]

theorem touched_values11 (k t : ℕ) (γ : ℝ) : touchedValues k t γ 1 1 = 1 := by
  simp [touchedValues]

theorem touched_left_value (k t r : ℕ) (γ : ℝ) (i : Fin 2) :
    goodsValue (touchedValues k t γ) i (partBundle (prefixAllocation (k+t) r) 0) =
      if i = 0 then 1 else 0 := by
  rw [prefix_left,goodsValue,sum_singleton]
  simp [touchedValues]

theorem touched_right_value_j (k t r : ℕ) (γ : ℝ) :
    goodsValue (touchedValues k t γ) 1 (partBundle (prefixAllocation (k+t) r) 1) = 1 := by
  have hmem : (1 : Fin (k+t+2)) ∈ partBundle (prefixAllocation (k+t) r) 1 := by
    rw [prefix_right_mem]
    simp
  unfold goodsValue
  rw [sum_eq_single_of_mem (1 : Fin (k+t+2)) hmem]
  · exact touched_values11 _ _ _
  · intro x hx hne
    have hval : x.val ≠ 1 := fun h => hne (Fin.ext h)
    simp [touchedValues, hval]

theorem touched_max_singleton (k t : ℕ) (γ : ℝ) (hγ : 1 < γ) (hγ₂ : γ < 2)
    (ht : 1/(t : ℝ) ≤ γ-1) :
    IsMaxNashSingleton (touchedValues k t γ) (prefixAllocation (k+t) 0) := by
  refine ⟨prefix_initial_singletons _, fun Y hY => ?_⟩
  obtain ⟨g,z,_,_,_,hp⟩ := singleton_goods _ Y hY
  rw [hp]
  have h0 := touched_le_one k t γ hγ₂ ht 0 g
  have h1 := touched_le_one k t γ hγ₂ ht 1 z
  have hn := touched_nonneg k t γ hγ 1 z
  have hb : nashProduct (touchedValues k t γ) (prefixAllocation (k+t) 0) = 1 := by
    rw [nashProduct, Fin.prod_univ_two, touched_left_value, touched_right_value_j]
    simp
  rw [hb]
  simpa using mul_le_mul h0 h1 hn zero_le_one

theorem touched_local (k t : ℕ) (γ : ℝ) (hγ : 1 < γ)
    (ht : 1/(t : ℝ) ≤ γ-1) :
    IsLocalOptimum γ (touchedValues k t γ) (prefixAllocation (k+t) 0) := by
  let X := prefixAllocation (k+t) 0
  let v := touchedValues k t γ
  have hcard : ∀ i, (partBundle X i).card = 1 := prefix_initial_singletons _
  have hnash : penalizedNashWelfare γ v X = 1 := by
    simp [penalizedNashWelfare, Fin.prod_univ_two, X, v, hcard,
      touched_left_value, touched_right_value_j]
  refine ⟨fun i => ?_, fun Y hy => ?_⟩
  · fin_cases i <;> simp [touched_left_value, touched_right_value_j]
  · rcases hy with ⟨hop,hgain⟩
    rw [hnash] at hgain
    rcases hop with ⟨i,g,hg,rfl⟩ | ⟨j,g,hg,hj,_⟩ | ⟨j,i,g,hij,hg,hj,_⟩
    · have hgX : X g = none := hg
      have hnot0 : g ∉ partBundle X 0 := fun hm => by rw [mem_bundle, hgX] at hm; contradiction
      have hnot1 : g ∉ partBundle X 1 := fun hm => by rw [mem_bundle, hgX] at hm; contradiction
      have hg0 : g.val ≠ 0 := by intro h; simp [prefixAllocation, h] at hg
      have hg1 : g.val ≠ 1 := by intro h; simp [prefixAllocation, h] at hg
      have hval0 : v 0 g ≤ γ-1 := by
        dsimp [v,touchedValues]
        simp only [ite_eq_right hg0]
        split_ifs <;> linarith
      have hval1 : v 1 g = 0 := by simp [v,touchedValues,hg1]
      fin_cases i
      · change 1 < penalizedNashWelfare γ v (Function.update X g (some 0)) at hgain
        have hh := bundle_update_other (X := X) (g := g) (i := (1 : Fin 2)) (o := some (0 : Fin 2))
          (by rw [hgX]; decide) (by decide)
        rw [penalizedNashWelfare, Fin.prod_univ_two, bundle_update_added, hh,
          card_insert_of_notMem hnot0, hcard, hcard] at hgain
        have hv0 : goodsValue v 0 (insert g (partBundle X 0)) = v 0 g + 1 := by
          rw [goodsValue, sum_insert hnot0]
          change v 0 g + goodsValue v 0 (partBundle X 0) = _
          rw [touched_left_value]
          simp
        rw [hv0, touched_right_value_j] at hgain
        simp at hgain
        have hcrit := (lt_div_iff₀ (show 0 < γ by linarith)).mp hgain
        linarith
      · change 1 < penalizedNashWelfare γ v (Function.update X g (some 1)) at hgain
        have hh := bundle_update_other (X := X) (g := g) (i := (0 : Fin 2)) (o := some (1 : Fin 2))
          (by rw [hgX]; decide) (by decide)
        rw [penalizedNashWelfare, Fin.prod_univ_two, bundle_update_added, hh,
          card_insert_of_notMem hnot1, hcard, hcard] at hgain
        have hv1 : goodsValue v 1 (insert g (partBundle X 1)) = 1 := by
          rw [goodsValue, sum_insert hnot1]
          change v 1 g + goodsValue v 1 (partBundle X 1) = _
          rw [hval1, touched_right_value_j, zero_add]
        rw [hv1, touched_left_value] at hgain
        simp at hgain
        have hcrit := (lt_div_iff₀ (show 0 < γ by linarith)).mp (show 1 < 1 / γ by simpa using hgain)
        linarith
    · rw [hcard] at hj
      omega
    · rw [hcard] at hj
      omega

def middleEmbedding (k t : ℕ) : Fin t ↪ Fin (k+t+2) where
  toFun j := ⟨k+1+j.val, by omega⟩
  inj' _ _ h := Fin.ext (by have he := congrArg Fin.val h; dsimp at he; omega)

def middleGoods (k t : ℕ) : Finset (Fin (k+t+2)) :=
  univ.map (middleEmbedding k t)

theorem mem_middleGoods (k t : ℕ) (g : Fin (k+t+2)) :
    g ∈ middleGoods k t ↔ k+1 ≤ g.val ∧ g.val ≤ k+t := by
  rw [middleGoods, mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    change k+1 ≤ k+1+j.val ∧ k+1+j.val ≤ k+t
    omega
  · intro ⟨h1,h2⟩
    refine ⟨⟨g.val-(k+1),by omega⟩, mem_univ _, Fin.ext ?_⟩
    change k+1+(g.val-(k+1)) = g.val
    omega

theorem middle_value (k t : ℕ) (γ : ℝ) (ht : 0 < t) :
    goodsValue (touchedValues k t γ) 0 (middleGoods k t) = 1 := by
  have h (j : Fin t) : touchedValues k t γ 0 (middleEmbedding k t j) = 1/(t : ℝ) := by
    have he : (middleEmbedding k t j).val = k+1+j.val := rfl
    simp [touchedValues, he, show k+1+j.val ≠ k+t+1 by omega]
  rw [goodsValue, middleGoods, sum_map]
  simp [h, nsmul_eq_mul, show (t : ℝ) ≠ 0 by exact_mod_cast ht.ne']

theorem touched_right_lower (k t r : ℕ) (hr : r < k+t) (γ : ℝ) (hγ : 1 < γ) (ht : 0 < t) :
    goodsValue (touchedValues k t γ) 0 (partBundle (prefixAllocation (k+t) r) 1) ≤ 1 := by
  let S := partBundle (prefixAllocation (k+t) r) 1
  let B := S.filter fun g => k+1 ≤ g.val
  have hzero (g : Fin (k+t+2)) (hg : g ∈ S) (h : ¬ k+1 ≤ g.val) :
      touchedValues k t γ 0 g = 0 := by
    have ⟨hp, hmax⟩ := (prefix_right_mem (k+t) r g).mp hg
    have hlast : g.val ≠ k+t+1 := by omega
    simp [touchedValues,hp.ne',hlast,h]
  have he : goodsValue (touchedValues k t γ) 0 S = goodsValue (touchedValues k t γ) 0 B := by
    unfold goodsValue
    dsimp only [B]
    rw [sum_filter]
    apply sum_congr rfl
    intro g hg
    by_cases h : k+1 ≤ g.val
    · simp [h]
    · simp [h,hzero g hg h]
  have hb : B ⊆ middleGoods k t := by
    intro g hg
    have ⟨hgS,hgk⟩ := mem_filter.mp hg
    have hlast := (prefix_right_mem (k+t) r g).mp hgS |>.2
    exact (mem_middleGoods k t g).mpr ⟨hgk,by omega⟩
  rw [show partBundle (prefixAllocation (k+t) r) 1 = S by rfl,he, ← middle_value _ _ γ ht]
  exact sum_le_sum_of_subset_of_nonneg hb (fun g _ _ => touched_nonneg k t γ hγ 0 g)

theorem touched_no_cycle (k t r : ℕ) (γ : ℝ) :
    ∀ σ : Equiv.Perm (Fin 2),
      ¬ IsEnvyCycleRotation (touchedValues k t γ) (prefixAllocation (k+t) r) σ := by
  intro σ hσ
  have hmove : σ 0 ≠ 0 := by
    intro hfix
    have h1 : σ 1 = 1 :=
      Fin.eq_one_of_ne_zero _ (fun h => by
        have he : (1 : Fin 2) = 0 := σ.injective (h.trans hfix.symm)
        exact (by decide : (1 : Fin 2) ≠ 0) he)
    have hident : σ = 1 := by
      apply Equiv.ext
      intro i
      fin_cases i
      · exact hfix
      · exact h1
    rw [hident] at hσ
    have hf := hσ.1
    simp at hf
  have hv := hσ.2 0 hmove
  rw [Fin.eq_one_of_ne_zero _ hmove, Envies, touched_right_value_j, touched_left_value] at hv
  norm_num at hv

theorem touched_source (k t r : ℕ) (hr : r < k+t) (γ : ℝ) (hγ : 1 < γ) (ht : 0 < t) :
    IsSource (touchedValues k t γ) (prefixAllocation (k+t) r) 1 := by
  intro i
  fin_cases i
  · change ¬ Envies (touchedValues k t γ) (prefixAllocation (k+t) r) 0 1
    rw [Envies, touched_left_value]
    simpa using touched_right_lower k t r hr γ hγ ht
  · exact lt_irrefl _

theorem touched_ece_reachable (k t : ℕ) (γ : ℝ) (hγ : 1 < γ) (ht : 0 < t) :
    Relation.ReflTransGen (IsECEStep (touchedValues k t γ))
      (prefixAllocation (k+t) 0) (prefixAllocation (k+t) (k+t)) := by
  have reach (r : ℕ) (hr : r ≤ k+t) :
      Relation.ReflTransGen (IsECEStep (touchedValues k t γ))
        (prefixAllocation (k+t) 0) (prefixAllocation (k+t) r) := by
    induction r with
    | zero => exact .refl
    | succ r ih =>
      have hr' : r < k+t := by omega
      obtain ⟨hnone,hupdate⟩ := prefix_add (k+t) r hr'
      refine (ih (by omega)).tail ⟨⟨⟨r+2,by omega⟩,hnone⟩, Or.inr ?_⟩
      exact ⟨touched_no_cycle k t r γ,1,⟨r+2,by omega⟩,touched_source k t r hr' γ hγ ht,hnone,hupdate⟩
  exact reach (k+t) le_rfl

end SearchSharpness
