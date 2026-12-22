import Mathlib
import Target

namespace SearchSharpness

theorem penalty_lt_two (γ : ℝ) (hγ : γ ≤ (1 + Real.sqrt 5) / 2) : γ < 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  nlinarith [Real.sqrt_nonneg 5]

theorem touched_piece_size (γ : ℝ) (hγ : 1 < γ) :
    ∃ t : ℕ, 0 < t ∧ 1 / (t : ℝ) ≤ γ - 1 := by
  obtain ⟨t, ht⟩ := exists_nat_gt (1 / (γ - 1))
  have hpos : 0 < (t : ℝ) := (div_pos one_pos (by linarith)).trans ht
  refine ⟨t, by exact_mod_cast hpos, ?_⟩
  have ht' := (div_lt_iff₀ (by linarith : 0 < γ - 1)).mp ht
  apply (div_le_iff₀ hpos).mpr
  nlinarith

theorem untouched_piece_size (γ α : ℝ) (k : ℕ) (hγ : 1 < γ) (hk : 1 ≤ k)
    (hAbove : pnwGuarantee γ k < α) (hCap : α ≤ 1 / γ) :
    ∃ t : ℝ, 1 - 1/γ < t ∧ (k+1 : ℝ)*t < 1 ∧
      (k : ℝ)*t / (1-(k : ℝ)*t) < α := by
  have hg : 0 < γ := by linarith
  have hK : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hcase : ¬ ((k : ℝ)+1)/k < γ := by
    intro h
    rw [pnwGuarantee, ite_eq_left h] at hAbove
    linarith
  have hγminor : γ ≤ ((k : ℝ)+1)/k := le_of_not_gt hcase
  have hbound : γ*(k : ℝ) ≤ k+1 := (le_div_iff₀ hK).mp hγminor
  have hden : 0 < (k : ℝ) - ((k : ℝ)-1)*γ := by nlinarith
  rw [pnwGuarantee, ite_eq_right hcase, min_lt_iff] at hAbove
  have hr := hAbove.resolve_left (not_lt_of_ge hCap)
  have hgt : 0 < α := (div_pos (mul_pos hK (by linarith)) hden).trans hr
  let p : ℝ := 1-1/γ
  have hp : 0 < p := by
    dsimp [p]
    have h1 : 1 / γ < 1 := (div_lt_iff₀ hg).mpr (by simpa using hγ)
    linarith
  have hpγ : p*γ = γ-1 := by dsimp [p]; field_simp
  have hdenγ : (1-(k : ℝ)*p)*γ = (k : ℝ)-((k : ℝ)-1)*γ := by nlinarith
  have hratio : (k : ℝ)*p < α*(1-(k : ℝ)*p) := by
    apply lt_of_mul_lt_mul_right _ hg.le
    have hcross := (div_lt_iff₀ hden).mp hr
    calc
      _ = (k : ℝ)*(γ-1) := by linear_combination (k : ℝ) * hpγ
      _ < _ := by simpa [mul_assoc, hdenγ] using hcross
  have hpfirst : p < 1/((k+1 : ℝ)) := by
    apply (lt_div_iff₀ (by positivity : 0 < (k+1 : ℝ))).mpr
    by_contra h
    push Not at h
    have hh : 0 < 1-(k : ℝ)*p := by
      exact pos_of_mul_pos_left (by simpa [hdenγ] using hden) hg.le
    have haone : α < 1 := hCap.trans_lt ((div_lt_iff₀ hg).mpr (by simpa using hγ))
    have hc := mul_lt_mul_of_pos_right haone hh
    have hpK : p ≤ (k : ℝ)*p := by nlinarith [mul_nonneg (sub_nonneg.mpr hk') hp.le]
    nlinarith
  have hpsecond : p < α / ((1+α)*(k : ℝ)) := by
    apply (lt_div_iff₀ (by positivity : 0 < (1+α)*(k : ℝ))).mpr
    nlinarith
  let c := min (1/(k+1 : ℝ)) (α/((1+α)*(k : ℝ)))
  have hpc : p < c := lt_min hpfirst hpsecond
  let t := (p+c)/2
  have hpt : p < t := by dsimp [t]; linarith
  have htc : t < c := by dsimp [t]; linarith
  have htk : (k+1 : ℝ)*t < 1 :=
    by simpa [mul_comm] using (lt_div_iff₀ (by positivity : 0 < (k+1 : ℝ))).mp (htc.trans_le (min_le_left _ _))
  have htpos : 0 < t := hp.trans hpt
  have htd : 0 < 1-(k : ℝ)*t := by nlinarith
  have htα := (lt_div_iff₀ (by positivity : 0 < (1+α)*(k : ℝ))).mp (htc.trans_le (min_le_right _ _))
  exact ⟨t, hpt, htk, (div_lt_iff₀ htd).mpr (by nlinarith)⟩

end SearchSharpness
