/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import JSP000568.Density

/-!
# Part II of Erdős Problem #697 (`1 / log 2 < α → δ(m, α) → 1`)

Clean-room Lean 4 proof following Hall (1992) `[Ha92]`, *J. Number Theory* 42(3), 313–319:
- Choose `z₀ = ⌊exp(m^η)⌋₊`, `z = ⌊exp(m^α / (2 α log m + 1))⌋₊`, `P_all = (Ioc z₀ z).filter Prime`.
- On each `k`-slice with `k ∈ [k₀, k₁]`, `k₀ = ⌈(α - 3η) log m⌉₊`, `k₁ = ⌊2α log m⌋₊`,
  every nonempty subset `S ⊆ P_n` satisfies `1 < ∏ S < exp(m^α)`.
- Compute first and second moments of `f(P) = #{S ⊆ P : S.Nonempty ∧ ∏ S ≡ 1 [MOD m]}`
  by element extraction + uniform Siegel–Walfisz (`exists_sum_primes_Ioc_mod_inv_sub_one_approx`)
  on `P_all`, sandwiching `elemSym` via `elemSym_le_pow_div_factorial` and
  `pow_div_factorial_sub_le_elemSym`.
- Apply Chebyshev to conclude `P(f(P) = 0 | |P| = k) → 0` uniformly for `k ∈ [k₀, k₁]`.
-/

@[expose] public section

open Filter Set Real Finset
open scoped Topology

namespace JSP000568

/-! ### Elementary inequalities & combinatorial identities -/

/-- Mean-value-style bound `b^j - a^j ≤ j * (b - a) * b^(j - 1)` for `0 ≤ a ≤ b`. -/
private lemma pow_sub_le_mul_sub_mul_pow {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) :
    b ^ j - a ^ j ≤ (j : ℝ) * (b - a) * b ^ (j - 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hb : 0 ≤ b := ha.trans hab
      have h1 : b ^ (j + 2) - a ^ (j + 2) =
          (b - a) * b ^ (j + 1) + a * (b ^ (j + 1) - a ^ (j + 1)) := by ring
      have h2 : a * (b ^ (j + 1) - a ^ (j + 1)) ≤
          b * (((j + 1 : ℕ) : ℝ) * (b - a) * b ^ j) := by
        calc a * (b ^ (j + 1) - a ^ (j + 1))
            ≤ b * (b ^ (j + 1) - a ^ (j + 1)) :=
              mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr (pow_le_pow_left₀ ha hab _))
          _ ≤ b * (((j + 1 : ℕ) : ℝ) * (b - a) * b ^ j) :=
              mul_le_mul_of_nonneg_left ih hb
      rw [h1, show j + 1 + 1 - 1 = j + 1 by omega]
      push_cast at h2 ⊢
      rw [show b * (((j : ℝ) + 1) * (b - a) * b ^ j) = ((j : ℝ) + 1) * (b - a) * b ^ (j + 1) by ring] at h2
      linarith

/-- Uniform `elemSym` sandwich for subsets `T ⊆ P_all` missing at most `k + 2` elements. -/
private lemma elemSym_sandwich {w : ℕ → ℝ} {P_all T : Finset ℕ} {k j : ℕ} {δ ε₀ : ℝ}
    (hsub : T ⊆ P_all) (hw_nn : ∀ p ∈ P_all, 0 ≤ w p) (hw_le : ∀ p ∈ P_all, w p ≤ δ)
    (hδ_nn : 0 ≤ δ) (hmiss : (P_all \ T).card ≤ k + 2) (hjk : j ≤ k)
    (hW1 : 1 ≤ ∑ p ∈ P_all, w p)
    (hε1 : (∑ p ∈ P_all, (w p) ^ 2) / 2 * (k : ℝ) ^ 2 / (∑ p ∈ P_all, w p) ^ 2 ≤ ε₀ / 2)
    (hε2 : (k : ℝ) * ((k : ℝ) + 2) * δ / (∑ p ∈ P_all, w p) ≤ ε₀ / 2) :
    (1 - ε₀) * ((∑ p ∈ P_all, w p) ^ j / (j.factorial : ℝ)) ≤ elemSym w T j ∧
      elemSym w T j ≤ (∑ p ∈ P_all, w p) ^ j / (j.factorial : ℝ) := by
  set W := ∑ p ∈ P_all, w p
  set WT := ∑ p ∈ T, w p
  set S2 := ∑ p ∈ P_all, (w p) ^ 2
  set S2T := ∑ p ∈ T, (w p) ^ 2
  have hW_pos : 0 < W := by linarith
  have hWT_nn : 0 ≤ WT := Finset.sum_nonneg fun p hp ↦ hw_nn p (hsub hp)
  have hWT_le : WT ≤ W := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ hw_nn p hp
  have hdiff : W - WT ≤ ((k : ℝ) + 2) * δ := by
    have heq : W - WT = ∑ p ∈ P_all \ T, w p := by
      have := Finset.sum_sdiff hsub (f := w); linarith
    rw [heq]
    calc ∑ p ∈ P_all \ T, w p
        ≤ ∑ _p ∈ P_all \ T, δ := Finset.sum_le_sum fun p hp ↦ hw_le p (Finset.sdiff_subset hp)
      _ = ((P_all \ T).card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 2) * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ_nn
          exact_mod_cast hmiss
  have hS2_le : S2T ≤ S2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have hupper : elemSym w T j ≤ W ^ j / (j.factorial : ℝ) :=
    (elemSym_mono_subset hsub hw_nn j).trans (elemSym_le_pow_div_factorial hw_nn j)
  refine ⟨?_, hupper⟩
  have hlo_base := pow_div_factorial_sub_le_elemSym (fun p hp ↦ hw_nn p (hsub hp)) j
  have hpow_loss : W ^ j / (j.factorial : ℝ) - WT ^ j / (j.factorial : ℝ) ≤
      (ε₀ / 2) * (W ^ j / (j.factorial : ℝ)) := by
    cases j with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_self]
      have hε_nn : 0 ≤ ε₀ / 2 := le_trans (by positivity) hε2
      linarith
    | succ j' =>
      have hj1 : ((j' + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      have hfac_pos : (0 : ℝ) < ((j' + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have h1 := pow_sub_le_mul_sub_mul_pow hWT_nn hWT_le (j' + 1)
      simp only [Nat.add_sub_cancel] at h1
      have h2 : W ^ (j' + 1) - WT ^ (j' + 1) ≤ (ε₀ / 2) * W ^ (j' + 1) := by
        calc W ^ (j' + 1) - WT ^ (j' + 1)
            ≤ ((j' + 1 : ℕ) : ℝ) * (W - WT) * W ^ j' := h1
          _ ≤ (k : ℝ) * (((k : ℝ) + 2) * δ) * W ^ j' := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hW_pos.le j')
              exact mul_le_mul hj1 hdiff (sub_nonneg.mpr hWT_le) (Nat.cast_nonneg k)
          _ = ((k : ℝ) * ((k : ℝ) + 2) * δ / W) * W ^ (j' + 1) := by
              rw [pow_succ']; field_simp [hW_pos.ne']
          _ ≤ (ε₀ / 2) * W ^ (j' + 1) :=
              mul_le_mul_of_nonneg_right hε2 (pow_nonneg hW_pos.le _)
      rw [← sub_div, show (ε₀ / 2) * (W ^ (j' + 1) / ((j' + 1).factorial : ℝ)) =
        ((ε₀ / 2) * W ^ (j' + 1)) / ((j' + 1).factorial : ℝ) by ring]
      exact div_le_div_of_nonneg_right h2 hfac_pos.le
  have hS2_loss : (if 2 ≤ j then (S2T / 2) * WT ^ (j - 2) / ((j - 2).factorial : ℝ) else 0) ≤
      (ε₀ / 2) * (W ^ j / (j.factorial : ℝ)) := by
    split_ifs with h2
    · have hj_eq : j = (j - 2) + 2 := by omega
      have hfac_eq : (j.factorial : ℝ) = ((j : ℝ) * ((j : ℝ) - 1)) * ((j - 2).factorial : ℝ) := by
        conv_lhs => rw [hj_eq, Nat.factorial_succ, Nat.factorial_succ]
        have h1 : (((j - 2 : ℕ) : ℝ) + 1 + 1) = (j : ℝ) := by
          rw [Nat.cast_sub h2, Nat.cast_ofNat]; ring
        have h2' : (((j - 2 : ℕ) : ℝ) + 1) = (j : ℝ) - 1 := by
          rw [Nat.cast_sub h2, Nat.cast_ofNat]; ring
        push_cast; rw [h1, h2']; ring
      have hjj : (j : ℝ) * ((j : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by
        have hjk_r : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
        have hj_pos : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        nlinarith
      have hWpow : W ^ j = W ^ 2 * W ^ (j - 2) := by rw [← pow_add, show 2 + (j - 2) = j by omega]
      calc (S2T / 2) * WT ^ (j - 2) / ((j - 2).factorial : ℝ)
          ≤ (S2 / 2) * W ^ (j - 2) / ((j - 2).factorial : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul (by linarith) (pow_le_pow_left₀ hWT_nn hWT_le _)
                (pow_nonneg hWT_nn _) (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)))
              (Nat.cast_nonneg _)
        _ = (S2 / 2 * ((j : ℝ) * ((j : ℝ) - 1)) / W ^ 2) * (W ^ j / (j.factorial : ℝ)) := by
            rw [hWpow, hfac_eq]
            have hf : ((j - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hjj_pos : (j : ℝ) * ((j : ℝ) - 1) ≠ 0 := by
              have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast h2
              nlinarith
            have hj1_ne : (j : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast h2
              linarith
            have hj_ne : (j : ℝ) ≠ 0 := by
              have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast h2
              linarith
            field_simp [hW_pos.ne', hf, hj1_ne, hj_ne]
        _ ≤ (S2 / 2 * (k : ℝ) ^ 2 / W ^ 2) * (W ^ j / (j.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hjj (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)))
                (by positivity)) (by positivity)
        _ ≤ (ε₀ / 2) * (W ^ j / (j.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right hε1 (by positivity)
    · have hε_nn : 0 ≤ ε₀ / 2 := le_trans (by positivity) hε2
      exact mul_nonneg hε_nn (by positivity)
  linarith [hlo_base, hpow_loss, hS2_loss]

/-- First-moment subset sum swap identity. -/
private lemma sum_powersetCard_count_subsets (w : ℕ → ℝ) (T : Finset ℕ) (k : ℕ)
    (R : Finset ℕ → Prop) [DecidablePred R] :
    ∑ P ∈ T.powersetCard k, (∏ p ∈ P, w p) *
        ((P.powerset.filter (fun S ↦ S.Nonempty ∧ R S)).card : ℝ) =
      ∑ S ∈ T.powerset.filter (fun S ↦ S.Nonempty ∧ S.card ≤ k ∧ R S),
        (∏ p ∈ S, w p) * elemSym w (T \ S) (k - S.card) := by
  have h1 : ∀ P ∈ T.powersetCard k,
      (∏ p ∈ P, w p) * ((P.powerset.filter (fun S ↦ S.Nonempty ∧ R S)).card : ℝ) =
      ∑ S ∈ T.powerset.filter (fun S ↦ S.Nonempty ∧ S.card ≤ k ∧ R S),
        if S ⊆ P then ∏ p ∈ P, w p else 0 := by
    intro P hP
    rcases Finset.mem_powersetCard.mp hP with ⟨hPT, hPcard⟩
    rw [← Finset.sum_filter]
    have hfilt : (T.powerset.filter (fun S ↦ S.Nonempty ∧ S.card ≤ k ∧ R S)).filter (· ⊆ P) =
        P.powerset.filter (fun S ↦ S.Nonempty ∧ R S) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨_, hne, _, hR⟩, hSP⟩; exact ⟨hSP, hne, hR⟩
      · rintro ⟨hSP, hne, hR⟩
        exact ⟨⟨hSP.trans hPT, hne, (Finset.card_le_card hSP).trans_eq hPcard, hR⟩, hSP⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rcases Finset.mem_filter.mp hS with ⟨hST_mem, _, hScard, _⟩
  have hST : S ⊆ T := Finset.mem_powerset.mp hST_mem
  rw [← Finset.sum_filter]
  dsimp [elemSym]
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun U _ ↦ S ∪ U) ?_ ?_ ?_ ?_
  · intro U hU
    rcases Finset.mem_powersetCard.mp hU with ⟨hUT, hUcard⟩
    have hdisj : Disjoint S U := Finset.disjoint_left.mpr fun x hxS hxU ↦
      (Finset.mem_sdiff.mp (hUT hxU)).2 hxS
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.union_subset hST (hUT.trans Finset.sdiff_subset), ?_⟩, Finset.subset_union_left⟩
    rw [Finset.card_union_of_disjoint hdisj, hUcard]; omega
  · intro U₁ h₁ U₂ h₂ heq
    have hd1 : Disjoint S U₁ := Finset.disjoint_left.mpr fun x hxS hxU ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp h₁).1 hxU)).2 hxS
    have hd2 : Disjoint S U₂ := Finset.disjoint_left.mpr fun x hxS hxU ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp h₂).1 hxU)).2 hxS
    simpa [hd1.sdiff_eq_right, hd2.sdiff_eq_right] using congrArg (fun X ↦ X \ S) heq
  · intro P hP
    rcases Finset.mem_filter.mp hP with ⟨hPc, hSP⟩
    rcases Finset.mem_powersetCard.mp hPc with ⟨hPT, hPcard⟩
    refine ⟨P \ S, Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset_sdiff hPT Finset.Subset.rfl, ?_⟩, Finset.union_sdiff_of_subset hSP⟩
    rw [Finset.card_sdiff_of_subset hSP, hPcard]
  · intro U hU
    have hdisj : Disjoint S U := Finset.disjoint_left.mpr fun x hxS hxU ↦
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hU).1 hxU)).2 hxS
    rw [Finset.prod_union hdisj]

/-- Element-extraction identity on `T.powersetCard (r + 1)`. -/
private lemma mul_sum_powersetCard_succ_filter (w : ℕ → ℝ) (T : Finset ℕ) (r : ℕ)
    (P : Finset ℕ → Prop) [DecidablePred P] (G : Finset ℕ → ℝ) :
    ((r + 1 : ℕ) : ℝ) * ∑ S ∈ (T.powersetCard (r + 1)).filter P, (∏ p ∈ S, w p) * G S =
      ∑ S' ∈ T.powersetCard r, (∏ p ∈ S', w p) *
        ∑ q ∈ (T \ S').filter (fun q ↦ P (insert q S')), w q * G (insert q S') := by
  have hlhs : ((r + 1 : ℕ) : ℝ) * ∑ S ∈ (T.powersetCard (r + 1)).filter P, (∏ p ∈ S, w p) * G S =
      ∑ S ∈ (T.powersetCard (r + 1)).filter P, ∑ q ∈ T,
        if q ∈ S then (∏ p ∈ S, w p) * G S else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
    rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1 with ⟨hST, hScard⟩
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hST,
      Finset.sum_const, hScard, nsmul_eq_mul]
  rw [hlhs, Finset.sum_comm]
  have hrhs : ∑ S' ∈ T.powersetCard r, (∏ p ∈ S', w p) *
        ∑ q ∈ (T \ S').filter (fun q ↦ P (insert q S')), w q * G (insert q S') =
      ∑ q ∈ T, ∑ S' ∈ (T.erase q).powersetCard r,
        if P (insert q S') then (∏ p ∈ insert q S', w p) * G (insert q S') else 0 := by
    calc ∑ S' ∈ T.powersetCard r, (∏ p ∈ S', w p) *
            ∑ q ∈ (T \ S').filter (fun q ↦ P (insert q S')), w q * G (insert q S')
        = ∑ S' ∈ T.powersetCard r, ∑ q ∈ T,
            if q ∉ S' ∧ P (insert q S') then
              (∏ p ∈ insert q S', w p) * G (insert q S')
            else 0 := by
          refine Finset.sum_congr rfl fun S' _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          have hfilt : (T.filter (fun q ↦ q ∉ S')) = T \ S' := by ext q; simp
          rw [← hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          by_cases hnq : q ∉ S'
          · simp only [hnq, not_false_eq_true, true_and, ↓reduceIte]
            split_ifs
            · rw [Finset.prod_insert hnq]; ring
            · rfl
          · simp [hnq]
      _ = ∑ q ∈ T, ∑ S' ∈ T.powersetCard r,
            if q ∉ S' ∧ P (insert q S') then
              (∏ p ∈ insert q S', w p) * G (insert q S')
            else 0 := Finset.sum_comm
      _ = ∑ q ∈ T, ∑ S' ∈ (T.erase q).powersetCard r,
            if P (insert q S') then (∏ p ∈ insert q S', w p) * G (insert q S') else 0 := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have hf : (T.powersetCard r).filter (fun S' ↦ q ∉ S') = (T.erase q).powersetCard r := by
            ext S'; simp only [Finset.mem_filter, Finset.mem_powersetCard]
            constructor
            · rintro ⟨⟨hsub, hcard⟩, hnq⟩
              exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hnq (h ▸ hx), hsub hx⟩, hcard⟩
            · rintro ⟨hsub, hcard⟩
              exact ⟨⟨hsub.trans (Finset.erase_subset q T), hcard⟩,
                fun hq ↦ (Finset.mem_erase.mp (hsub hq)).1 rfl⟩
          rw [← hf, Finset.sum_filter]
          refine Finset.sum_congr rfl fun S' _ ↦ ?_
          by_cases hnq : q ∉ S' <;> simp [hnq]
  rw [hrhs]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun S _ ↦ S.erase q) ?_ ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSP, hqS⟩
    rcases Finset.mem_filter.mp hSP with ⟨hSc, hP⟩
    rcases Finset.mem_powersetCard.mp hSc with ⟨hST, hcard⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset_erase q hST, by rw [Finset.card_erase_of_mem hqS, hcard]; omega⟩, ?_⟩
    rwa [Finset.insert_erase hqS]
  · intro S₁ h₁ S₂ h₂ heq
    rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
      ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, heq]
  · intro S' hS'
    rcases Finset.mem_filter.mp hS' with ⟨hSc, hP⟩
    rcases Finset.mem_powersetCard.mp hSc with ⟨hST, hcard⟩
    have hnq : q ∉ S' := fun h ↦ (Finset.mem_erase.mp (hST h)).1 rfl
    exact ⟨insert q S', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hq (hST.trans (Finset.erase_subset q T)),
        by rw [Finset.card_insert_of_notMem hnq, hcard]⟩, hP⟩, Finset.mem_insert_self q S'⟩,
      Finset.erase_insert hnq⟩
  · intro S hS
    rw [Finset.insert_erase (Finset.mem_filter.mp hS).2]

private lemma isUnit_inv_of_coprime {m c : ℕ} (hc : c.Coprime m) : IsUnit ((c : ZMod m)⁻¹) := by
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime c hc
  refine ⟨u⁻¹, ?_⟩
  have hmul_inv : (c : ZMod m) * (c : ZMod m)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ⟨u, rfl⟩
  have hu_inv : ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (c : ZMod m) = 1 := Units.inv_mul u
  calc ((u⁻¹ : (ZMod m)ˣ) : ZMod m)
      = ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * ((c : ZMod m) * (c : ZMod m)⁻¹) := by
          rw [hmul_inv, mul_one]
    _ = (((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (c : ZMod m)) * (c : ZMod m)⁻¹ := by
          rw [mul_assoc]
    _ = (c : ZMod m)⁻¹ := by rw [hu_inv, one_mul]

/-- Single-congruence AP sum helper: for any `c` coprime to `m`,
`|∑_{q ∈ P_all, (c * q) % m = 1 % m} w q - W / φ(m)| ≤ err`. -/
private lemma ap_mul_inv_approx {m : ℕ} (hm : 1 ≤ m) {P_all : Finset ℕ} {w : ℕ → ℝ} {W err : ℝ}
    (hAP : ∀ r : ℕ, r.Coprime m →
      |(∑ q ∈ P_all.filter (fun q ↦ q % m = r % m), w q) - W / (m.totient : ℝ)| ≤ err)
    {c : ℕ} (hc : c.Coprime m) :
    |(∑ q ∈ P_all.filter (fun q ↦ (c * q) % m = 1 % m), w q) - W / (m.totient : ℝ)| ≤ err := by
  let hnm : NeZero m := ⟨by omega⟩
  let r : ℕ := ((c : ZMod m)⁻¹).val
  have hc_unit : IsUnit (c : ZMod m) := (ZMod.isUnit_iff_coprime c m).mpr hc
  have hr_cop : r.Coprime m := (ZMod.isUnit_iff_coprime r m).mp (by
    rw [ZMod.natCast_zmod_val]; exact isUnit_inv_of_coprime hc)
  have hf : P_all.filter (fun q ↦ (c * q) % m = 1 % m) =
      P_all.filter (fun q ↦ q % m = r % m) := by
    ext q; simp only [Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro hmod
      have h1 : (c : ZMod m) * (q : ZMod m) = 1 := by
        rw [← Nat.cast_mul, ← Nat.cast_one]
        exact (ZMod.natCast_eq_natCast_iff' (c * q) 1 m).mpr hmod
      have hq : (q : ZMod m) = (r : ZMod m) := by
        rw [ZMod.natCast_zmod_val]
        have := congrArg (fun x : ZMod m ↦ (c : ZMod m)⁻¹ * x) h1
        rw [← mul_assoc, ZMod.inv_mul_of_unit _ hc_unit, one_mul, mul_one] at this
        exact this
      exact (ZMod.natCast_eq_natCast_iff' q r m).mp hq
    · intro hmod
      have hq : (q : ZMod m) = (c : ZMod m)⁻¹ := by
        have := (ZMod.natCast_eq_natCast_iff' q r m).mpr hmod
        rwa [ZMod.natCast_zmod_val] at this
      have h1 : (c : ZMod m) * (q : ZMod m) = 1 := by
        rw [hq, ZMod.mul_inv_of_unit _ hc_unit]
      rw [← Nat.cast_mul, ← Nat.cast_one] at h1
      exact (ZMod.natCast_eq_natCast_iff' (c * q) 1 m).mp h1
  rw [hf]
  exact hAP r hr_cop

/-- Upper bound for a single congruence sum over `y`-subsets of `T ⊆ P_all`. -/
private lemma single_congruence_sum_le {m y : ℕ} (hm : 1 ≤ m) {P_all T : Finset ℕ}
    {w : ℕ → ℝ} {c : ℕ} {B_ap : ℝ} (hy : 1 ≤ y) (hTP : T ⊆ P_all)
    (hP_cop : ∀ p ∈ P_all, p.Coprime m) (hc : c.Coprime m)
    (hw_nn : ∀ p ∈ P_all, 0 ≤ w p) (hB_nn : 0 ≤ B_ap)
    (hAP : ∀ r : ℕ, r.Coprime m →
      ∑ q ∈ P_all.filter (fun q ↦ q % m = r % m), w q ≤ B_ap) :
    ∑ Y ∈ (T.powersetCard y).filter (fun Y ↦ (c * ∏ p ∈ Y, p) % m = 1 % m), ∏ p ∈ Y, w p ≤
      B_ap * (∑ p ∈ P_all, w p) ^ (y - 1) / (y.factorial : ℝ) := by
  cases y with
  | zero => omega
  | succ y' =>
    have hmul := mul_sum_powersetCard_succ_filter w T y'
      (fun Y ↦ (c * ∏ p ∈ Y, p) % m = 1 % m) (fun _ ↦ 1)
    simp only [mul_one, Nat.add_sub_cancel] at hmul ⊢
    have hbound : ((y' + 1 : ℕ) : ℝ) *
        ∑ Y ∈ (T.powersetCard (y' + 1)).filter (fun Y ↦ (c * ∏ p ∈ Y, p) % m = 1 % m),
          ∏ p ∈ Y, w p ≤
        B_ap * (∑ p ∈ P_all, w p) ^ y' / (y'.factorial : ℝ) := by
      rw [hmul]
      calc ∑ Y' ∈ T.powersetCard y', (∏ p ∈ Y', w p) *
              ∑ q ∈ (T \ Y').filter (fun q ↦ (c * ∏ p ∈ insert q Y', p) % m = 1 % m), w q
          ≤ ∑ Y' ∈ T.powersetCard y', (∏ p ∈ Y', w p) * B_ap := by
            refine Finset.sum_le_sum fun Y' hY' ↦ mul_le_mul_of_nonneg_left ?_
              (Finset.prod_nonneg fun p hp ↦ hw_nn p (hTP ((Finset.mem_powersetCard.mp hY').1 hp)))
            have hcY : (c * ∏ p ∈ Y', p).Coprime m := hc.mul_left
              (Nat.Coprime.prod_left fun p hp ↦ hP_cop p (hTP ((Finset.mem_powersetCard.mp hY').1 hp)))
            have hsub : (T \ Y').filter (fun q ↦ (c * ∏ p ∈ insert q Y', p) % m = 1 % m) ⊆
                P_all.filter (fun q ↦ ((c * ∏ p ∈ Y', p) * q) % m = 1 % m) := fun q hq ↦ by
              rcases Finset.mem_filter.mp hq with ⟨hqT, hmod⟩
              have hnq : q ∉ Y' := (Finset.mem_sdiff.mp hqT).2
              rw [Finset.prod_insert hnq] at hmod
              exact Finset.mem_filter.mpr ⟨hTP (Finset.sdiff_subset hqT),
                by rwa [show (c * ∏ p ∈ Y', p) * q = c * (q * ∏ p ∈ Y', p) by ring]⟩
            calc _ ≤ ∑ q ∈ P_all.filter (fun q ↦ ((c * ∏ p ∈ Y', p) * q) % m = 1 % m), w q :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
                      hw_nn p (Finset.mem_filter.mp hp).1
              _ ≤ B_ap := by
                    let hnm : NeZero m := ⟨by omega⟩
                    let r : ℕ := (((c * ∏ p ∈ Y', p : ℕ) : ZMod m)⁻¹).val
                    have hu : IsUnit (((c * ∏ p ∈ Y', p : ℕ) : ZMod m)) :=
                      (ZMod.isUnit_iff_coprime _ m).mpr hcY
                    have hr_cop : r.Coprime m := (ZMod.isUnit_iff_coprime r m).mp (by
                      rw [ZMod.natCast_zmod_val]; exact isUnit_inv_of_coprime hcY)
                    have hfeq : P_all.filter (fun q ↦ ((c * ∏ p ∈ Y', p) * q) % m = 1 % m) =
                        P_all.filter (fun q ↦ q % m = r % m) := by
                      ext q; simp only [Finset.mem_filter]
                      refine and_congr_right fun _ ↦ ⟨fun hm1 ↦ ?_, fun hm1 ↦ ?_⟩
                      · have h1 : ((c * ∏ p ∈ Y', p : ℕ) : ZMod m) * (q : ZMod m) = 1 := by
                          rw [← Nat.cast_mul, ← Nat.cast_one]
                          exact (ZMod.natCast_eq_natCast_iff' _ 1 m).mpr hm1
                        have hq : (q : ZMod m) = (r : ZMod m) := by
                          rw [ZMod.natCast_zmod_val]
                          have := congrArg (fun x : ZMod m ↦
                            ((c * ∏ p ∈ Y', p : ℕ) : ZMod m)⁻¹ * x) h1
                          rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul, mul_one] at this
                          exact this
                        exact (ZMod.natCast_eq_natCast_iff' q r m).mp hq
                      · have hq : (q : ZMod m) = ((c * ∏ p ∈ Y', p : ℕ) : ZMod m)⁻¹ := by
                          have := (ZMod.natCast_eq_natCast_iff' q r m).mpr hm1
                          rwa [ZMod.natCast_zmod_val] at this
                        have h1 : ((c * ∏ p ∈ Y', p : ℕ) : ZMod m) * (q : ZMod m) = 1 := by
                          rw [hq, ZMod.mul_inv_of_unit _ hu]
                        rw [← Nat.cast_mul, ← Nat.cast_one] at h1
                        exact (ZMod.natCast_eq_natCast_iff' _ 1 m).mp h1
                    rw [hfeq]; exact hAP r hr_cop
        _ = elemSym w T y' * B_ap := by dsimp [elemSym]; rw [← Finset.sum_mul]
        _ ≤ ((∑ p ∈ P_all, w p) ^ y' / (y'.factorial : ℝ)) * B_ap :=
            mul_le_mul_of_nonneg_right
              ((elemSym_mono_subset hTP hw_nn y').trans (elemSym_le_pow_div_factorial hw_nn y')) hB_nn
        _ = B_ap * (∑ p ∈ P_all, w p) ^ y' / (y'.factorial : ℝ) := by ring
    have hy1_pos : (0 : ℝ) < (y' + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    rw [Nat.factorial_succ, Nat.cast_mul, le_div_iff₀ (mul_pos hy1_pos (Nat.cast_pos.mpr (Nat.factorial_pos y')))]
    have := (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos y'))).mp hbound
    nlinarith

/-- Disjoint-triple congruence upper bound: used uniformly for all 3 cases of `S₁ ≠ S₂`. -/
private lemma triple_congruence_sum_le {m k x y z : ℕ} (hm : 1 ≤ m)
    {P_all : Finset ℕ} {w : ℕ → ℝ} {B_ap : ℝ}
    (hy : 1 ≤ y) (hz : 1 ≤ z) (hxyz : x + y + z ≤ k)
    (hP_cop : ∀ p ∈ P_all, p.Coprime m) (hw_nn : ∀ p ∈ P_all, 0 ≤ w p) (hB_nn : 0 ≤ B_ap)
    (hAP : ∀ r : ℕ, r.Coprime m →
      ∑ q ∈ P_all.filter (fun q ↦ q % m = r % m), w q ≤ B_ap) :
    ∑ X ∈ P_all.powersetCard x,
      ∑ Y ∈ (P_all \ X).powersetCard y,
        ∑ Z ∈ (P_all \ (X ∪ Y)).powersetCard z,
          (if ((∏ p ∈ X, p) * (∏ p ∈ Y, p)) % m = 1 % m ∧
              ((∏ p ∈ X, p) * (∏ p ∈ Z, p)) % m = 1 % m then
            (∏ p ∈ X ∪ Y ∪ Z, w p) * elemSym w (P_all \ (X ∪ Y ∪ Z)) (k - (x + y + z))
          else 0) ≤
      B_ap ^ 2 * (∑ p ∈ P_all, w p) ^ (k - 2) /
        ((x.factorial : ℝ) * (y.factorial : ℝ) * (z.factorial : ℝ) *
          ((k - (x + y + z)).factorial : ℝ)) := by
  set W := ∑ p ∈ P_all, w p
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hw_nn
  set K0 := W ^ (k - (x + y + z)) / ((k - (x + y + z)).factorial : ℝ)
  have hK0_nn : 0 ≤ K0 := by positivity
  calc _ ≤ ∑ X ∈ P_all.powersetCard x,
            ∑ Y ∈ (P_all \ X).powersetCard y,
              ∑ Z ∈ (P_all \ (X ∪ Y)).powersetCard z,
                (if ((∏ p ∈ X, p) * (∏ p ∈ Y, p)) % m = 1 % m ∧
                    ((∏ p ∈ X, p) * (∏ p ∈ Z, p)) % m = 1 % m then
                  ((∏ p ∈ X, w p) * (∏ p ∈ Y, w p) * (∏ p ∈ Z, w p)) * K0
                else 0) := by
          refine Finset.sum_le_sum fun X hX ↦ Finset.sum_le_sum fun Y hY ↦
            Finset.sum_le_sum fun Z hZ ↦ ?_
          split_ifs with hcond
          · have hdXY : Disjoint X Y := Finset.disjoint_left.mpr fun p h1 h2 ↦
              (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hY).1 h2)).2 h1
            have hdXZ : Disjoint (X ∪ Y) Z := Finset.disjoint_left.mpr fun p h1 h2 ↦
              (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hZ).1 h2)).2 h1
            rw [Finset.prod_union hdXZ, Finset.prod_union hdXY]
            refine mul_le_mul_of_nonneg_left
              ((elemSym_mono_subset Finset.sdiff_subset hw_nn _).trans
                (elemSym_le_pow_div_factorial hw_nn _))
              (mul_nonneg (mul_nonneg
                (Finset.prod_nonneg fun p hp ↦ hw_nn p ((Finset.mem_powersetCard.mp hX).1 hp))
                (Finset.prod_nonneg fun p hp ↦ hw_nn p (Finset.sdiff_subset ((Finset.mem_powersetCard.mp hY).1 hp))))
                (Finset.prod_nonneg fun p hp ↦ hw_nn p (Finset.sdiff_subset ((Finset.mem_powersetCard.mp hZ).1 hp))))
          · exact le_rfl
    _ ≤ ∑ X ∈ P_all.powersetCard x, K0 * (∏ p ∈ X, w p) *
          (∑ Y ∈ ((P_all \ X).powersetCard y).filter (fun Y ↦ ((∏ p ∈ X, p) * ∏ p ∈ Y, p) % m = 1 % m),
            ∏ p ∈ Y, w p) *
          (∑ Z ∈ ((P_all \ X).powersetCard z).filter (fun Z ↦ ((∏ p ∈ X, p) * ∏ p ∈ Z, p) % m = 1 % m),
            ∏ p ∈ Z, w p) := by
          refine Finset.sum_le_sum fun X hX ↦ ?_
          have hXp : 0 ≤ ∏ p ∈ X, w p :=
            Finset.prod_nonneg fun p hp ↦ hw_nn p ((Finset.mem_powersetCard.mp hX).1 hp)
          have hstep : K0 * (∏ p ∈ X, w p) *
                (∑ Y ∈ ((P_all \ X).powersetCard y).filter (fun Y ↦ ((∏ p ∈ X, p) * ∏ p ∈ Y, p) % m = 1 % m),
                  ∏ p ∈ Y, w p) *
                (∑ Z ∈ ((P_all \ X).powersetCard z).filter (fun Z ↦ ((∏ p ∈ X, p) * ∏ p ∈ Z, p) % m = 1 % m),
                  ∏ p ∈ Z, w p) =
              ∑ Y ∈ (P_all \ X).powersetCard y,
                (if ((∏ p ∈ X, p) * ∏ p ∈ Y, p) % m = 1 % m then
                  K0 * (∏ p ∈ X, w p) * (∏ p ∈ Y, w p) *
                    ∑ Z ∈ ((P_all \ X).powersetCard z).filter (fun Z ↦ ((∏ p ∈ X, p) * ∏ p ∈ Z, p) % m = 1 % m),
                      ∏ p ∈ Z, w p
                 else 0) := by
            rw [← Finset.sum_filter, mul_assoc (K0 * ∏ p ∈ X, w p), Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hstep]
          refine Finset.sum_le_sum fun Y hY ↦ ?_
          have hYp : 0 ≤ ∏ p ∈ Y, w p :=
            Finset.prod_nonneg fun p hp ↦ hw_nn p (Finset.sdiff_subset ((Finset.mem_powersetCard.mp hY).1 hp))
          by_cases hcY : ((∏ p ∈ X, p) * ∏ p ∈ Y, p) % m = 1 % m
          · simp only [hcY, true_and, ↓reduceIte]
            have hsubZ : ((P_all \ (X ∪ Y)).powersetCard z).filter
                  (fun Z ↦ ((∏ p ∈ X, p) * ∏ p ∈ Z, p) % m = 1 % m) ⊆
                ((P_all \ X).powersetCard z).filter
                  (fun Z ↦ ((∏ p ∈ X, p) * ∏ p ∈ Z, p) % m = 1 % m) := fun Z hZ ↦ by
              rcases Finset.mem_filter.mp hZ with ⟨hZc, hmod⟩
              exact Finset.mem_filter.mpr ⟨Finset.powersetCard_mono
                (Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.subset_union_left) hZc, hmod⟩
            calc ∑ Z ∈ (P_all \ (X ∪ Y)).powersetCard z,
                    (if ((∏ p ∈ X, p) * ∏ p ∈ Z, p) % m = 1 % m then
                      (∏ p ∈ X, w p) * (∏ p ∈ Y, w p) * (∏ p ∈ Z, w p) * K0 else 0)
                = K0 * (∏ p ∈ X, w p) * (∏ p ∈ Y, w p) *
                    ∑ Z ∈ ((P_all \ (X ∪ Y)).powersetCard z).filter
                      (fun Z ↦ ((∏ p ∈ X, p) * ∏ p ∈ Z, p) % m = 1 % m), ∏ p ∈ Z, w p := by
                    rw [Finset.mul_sum, Finset.sum_filter]
                    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
              _ ≤ K0 * (∏ p ∈ X, w p) * (∏ p ∈ Y, w p) *
                    ∑ Z ∈ ((P_all \ X).powersetCard z).filter
                      (fun Z ↦ ((∏ p ∈ X, p) * ∏ p ∈ Z, p) % m = 1 % m), ∏ p ∈ Z, w p :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsubZ
                      fun Z hZ _ ↦ Finset.prod_nonneg fun p hp ↦
                        hw_nn p (Finset.sdiff_subset ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hZ).1).1 hp)))
                      (mul_nonneg (mul_nonneg hK0_nn hXp) hYp)
              _ = _ := by ring
          · simp [hcY]
    _ ≤ ∑ X ∈ P_all.powersetCard x, K0 * (∏ p ∈ X, w p) *
          (B_ap * W ^ (y - 1) / (y.factorial : ℝ)) *
          (B_ap * W ^ (z - 1) / (z.factorial : ℝ)) := by
          refine Finset.sum_le_sum fun X hX ↦ ?_
          have hXp : 0 ≤ ∏ p ∈ X, w p :=
            Finset.prod_nonneg fun p hp ↦ hw_nn p ((Finset.mem_powersetCard.mp hX).1 hp)
          have hcX : (∏ p ∈ X, p).Coprime m :=
            Nat.Coprime.prod_left fun p hp ↦ hP_cop p ((Finset.mem_powersetCard.mp hX).1 hp)
          have hY_bd : ∑ Y ∈ ((P_all \ X).powersetCard y).filter
              (fun Y ↦ ((∏ p ∈ X, p) * ∏ p ∈ Y, p) % m = 1 % m), ∏ p ∈ Y, w p ≤
              B_ap * W ^ (y - 1) / (y.factorial : ℝ) :=
            single_congruence_sum_le hm hy Finset.sdiff_subset hP_cop hcX hw_nn hB_nn hAP
          have hZ_bd : ∑ Z ∈ ((P_all \ X).powersetCard z).filter
              (fun Z ↦ ((∏ p ∈ X, p) * ∏ p ∈ Z, p) % m = 1 % m), ∏ p ∈ Z, w p ≤
              B_ap * W ^ (z - 1) / (z.factorial : ℝ) :=
            single_congruence_sum_le hm hz Finset.sdiff_subset hP_cop hcX hw_nn hB_nn hAP
          have hZ_nn : 0 ≤ ∑ Z ∈ ((P_all \ X).powersetCard z).filter
              (fun Z ↦ ((∏ p ∈ X, p) * ∏ p ∈ Z, p) % m = 1 % m), ∏ p ∈ Z, w p :=
            Finset.sum_nonneg fun Z hZ ↦ Finset.prod_nonneg fun p hp ↦
              hw_nn p (Finset.sdiff_subset ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hZ).1).1 hp))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hY_bd (mul_nonneg hK0_nn hXp)) hZ_bd hZ_nn
            (mul_nonneg (mul_nonneg hK0_nn hXp) (by positivity))
    _ = K0 * elemSym w P_all x * (B_ap * W ^ (y - 1) / (y.factorial : ℝ)) *
          (B_ap * W ^ (z - 1) / (z.factorial : ℝ)) := by
          dsimp [elemSym]; rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ K0 * (W ^ x / (x.factorial : ℝ)) * (B_ap * W ^ (y - 1) / (y.factorial : ℝ)) *
          (B_ap * W ^ (z - 1) / (z.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (elemSym_le_pow_div_factorial hw_nn x) hK0_nn)
            (by positivity)) (by positivity)
    _ = B_ap ^ 2 * W ^ (k - 2) /
          ((x.factorial : ℝ) * (y.factorial : ℝ) * (z.factorial : ℝ) *
            ((k - (x + y + z)).factorial : ℝ)) := by
          dsimp [K0]
          have hpow : W ^ (k - (x + y + z)) * W ^ x * W ^ (y - 1) * W ^ (z - 1) = W ^ (k - 2) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          have hfx : (x.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hfy : (y.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hfz : (z.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hfk : ((k - (x + y + z)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hfx, hfy, hfz, hfk]
          linear_combination B_ap ^ 2 * hpow

private lemma finset_inter_union_sdiff (A B : Finset ℕ) : (A ∩ B) ∪ (A \ B) = A := by
  ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

private lemma finset_disjoint_inter_sdiff (A B : Finset ℕ) : Disjoint (A ∩ B) (A \ B) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2

private lemma finset_union_sdiff_self (A B : Finset ℕ) : A ∪ (B \ A) = A ∪ B := by
  ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto

/-- Multinomial pair sum identity:
`∑_{a ≥ 0, b ≥ 1, c ≥ 1, a+b+c ≤ k} k!/(a!b!c!(k-a-b-c)!) +`
`2 * ∑_{a ≥ 1, b ≥ 1, a+b ≤ k} k!/(a!b!(k-a-b)!) ≤ (2^k - 1)^2`. -/
private lemma multinomial_three_cases_le (k : ℕ) :
    (∑ x ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
        (fun x ↦ 1 ≤ x.1 + x.2.1 ∧ 1 ≤ x.1 + x.2.2 ∧ x.1 + x.2.1 + x.2.2 ≤ k),
      (k.factorial : ℝ) / ((x.1.factorial : ℝ) * (x.2.1.factorial : ℝ) *
        (x.2.2.factorial : ℝ) * ((k - (x.1 + x.2.1 + x.2.2)).factorial : ℝ))) ≤
      ((2 : ℝ) ^ k - 1) ^ 2 := by
  let U : Finset ℕ := Finset.range k
  let pairs : Finset (Finset ℕ × Finset ℕ) :=
    (U.powerset.filter Finset.Nonempty) ×ˢ (U.powerset.filter Finset.Nonempty)
  have hpairs_card : (pairs.card : ℝ) = ((2 : ℝ) ^ k - 1) ^ 2 := by
    have h1 : (U.powerset.filter Finset.Nonempty).card = 2 ^ k - 1 := by
      have heq : U.powerset.filter Finset.Nonempty = U.powerset.erase ∅ := by
        ext S; simp [Finset.nonempty_iff_ne_empty, and_comm]
      rw [heq, Finset.card_erase_of_mem (Finset.empty_mem_powerset U),
        Finset.card_powerset, Finset.card_range]
    rw [Finset.card_product, h1, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow k 2 (by norm_num)),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sq]
  rw [← hpairs_card]
  let idx := (Finset.range (k + 1) ×ˢ Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
    (fun x ↦ 1 ≤ x.1 + x.2.1 ∧ 1 ≤ x.1 + x.2.2 ∧ x.1 + x.2.1 + x.2.2 ≤ k)
  let fiber (x : ℕ × ℕ × ℕ) :=
    pairs.filter (fun p ↦ (p.1 ∩ p.2).card = x.1 ∧ (p.1 \ p.2).card = x.2.1 ∧ (p.2 \ p.1).card = x.2.2)
  have hcard_fiber : ∀ x ∈ idx,
      ((fiber x).card : ℝ) = (k.factorial : ℝ) / ((x.1.factorial : ℝ) * (x.2.1.factorial : ℝ) *
        (x.2.2.factorial : ℝ) * ((k - (x.1 + x.2.1 + x.2.2)).factorial : ℝ)) := by
    rintro ⟨a, b, c⟩ hx
    have hsum_le : a + b + c ≤ k := (Finset.mem_filter.mp hx).2.2.2
    have h1ab : 1 ≤ a + b := (Finset.mem_filter.mp hx).2.1
    have h1ac : 1 ≤ a + c := (Finset.mem_filter.mp hx).2.2.1
    have hcnt : (fiber (a, b, c)).card =
        k.choose a * (k - a).choose b * (k - a - b).choose c := by
      have hbij : (fiber (a, b, c)).card =
          ∑ A ∈ U.powersetCard a, ∑ B ∈ (U \ A).powersetCard b,
            ((U \ (A ∪ B)).powersetCard c).card := by
        calc (fiber (a, b, c)).card
            = ((U.powersetCard a).sigma fun A ↦ ((U \ A).powersetCard b).sigma fun B ↦
                (U \ (A ∪ B)).powersetCard c).card := by
              refine Finset.card_bij (fun p _ ↦ ⟨p.1 ∩ p.2, ⟨p.1 \ p.2, p.2 \ p.1⟩⟩) ?_ ?_ ?_
              · rintro ⟨S₁, S₂⟩ hp
                rcases Finset.mem_filter.mp hp with ⟨hp_mem, ha, hb, hc⟩
                rcases Finset.mem_product.mp hp_mem with ⟨h1, h2⟩
                have h1U := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
                have h2U := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
                refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
                  ⟨Finset.inter_subset_left.trans h1U, ha⟩, Finset.mem_sigma.mpr
                  ⟨Finset.mem_powersetCard.mpr ⟨fun t ht ↦ Finset.mem_sdiff.mpr
                    ⟨h1U (Finset.mem_sdiff.mp ht).1, fun hi ↦
                      (Finset.mem_sdiff.mp ht).2 (Finset.mem_inter.mp hi).2⟩, hb⟩,
                   Finset.mem_powersetCard.mpr ⟨fun t ht ↦ Finset.mem_sdiff.mpr
                    ⟨h2U (Finset.mem_sdiff.mp ht).1, fun hun ↦ by
                      rcases Finset.mem_union.mp hun with hi | hs
                      · exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_inter.mp hi).1
                      · exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_sdiff.mp hs).1⟩, hc⟩⟩⟩
              · rintro ⟨S₁, S₂⟩ _ ⟨T₁, T₂⟩ _ heq
                have hi : S₁ ∩ S₂ = T₁ ∩ T₂ := congrArg Sigma.fst heq
                have hrest := eq_of_heq (Sigma.mk.inj heq).2
                have hs1 : S₁ \ S₂ = T₁ \ T₂ := congrArg Sigma.fst hrest
                have hs2 : S₂ \ S₁ = T₂ \ T₁ := eq_of_heq (Sigma.mk.inj hrest).2
                refine Prod.ext ?_ ?_
                · rw [← finset_inter_union_sdiff S₁ S₂, ← finset_inter_union_sdiff T₁ T₂, hi, hs1]
                · rw [Finset.inter_comm S₁ S₂] at hi; rw [Finset.inter_comm T₁ T₂] at hi
                  rw [← finset_inter_union_sdiff S₂ S₁, ← finset_inter_union_sdiff T₂ T₁, hi, hs2]
              · rintro ⟨A, B, C⟩ hmem
                rcases Finset.mem_sigma.mp hmem with ⟨hA, hBC⟩
                rcases Finset.mem_sigma.mp hBC with ⟨hB, hC⟩
                rcases Finset.mem_powersetCard.mp hA with ⟨hAU, hAc⟩
                rcases Finset.mem_powersetCard.mp hB with ⟨hBU, hBc⟩
                rcases Finset.mem_powersetCard.mp hC with ⟨hCU, hCc⟩
                have hdAB : Disjoint A B := Finset.disjoint_left.mpr fun t h1 h2 ↦
                  (Finset.mem_sdiff.mp (hBU h2)).2 h1
                have hdAC : Disjoint A C := Finset.disjoint_left.mpr fun t h1 h2 ↦
                  (Finset.mem_sdiff.mp (hCU h2)).2 (Finset.mem_union_left B h1)
                have hdBC : Disjoint B C := Finset.disjoint_left.mpr fun t h1 h2 ↦
                  (Finset.mem_sdiff.mp (hCU h2)).2 (Finset.mem_union_right A h1)
                have hI : (A ∪ B) ∩ (A ∪ C) = A := by
                  ext t; simp only [Finset.mem_inter, Finset.mem_union]
                  constructor
                  · rintro ⟨h1 | h1, h2 | h2⟩
                    · exact h1
                    · exact h1
                    · exact h2
                    · exact absurd h2 (Finset.disjoint_left.mp hdBC h1)
                  · intro h; exact ⟨Or.inl h, Or.inl h⟩
                have hD1 : (A ∪ B) \ (A ∪ C) = B := by
                  ext t; simp only [Finset.mem_sdiff, Finset.mem_union]
                  constructor
                  · rintro ⟨h | h, hn⟩
                    · exact absurd (Or.inl h) hn
                    · exact h
                  · intro h; exact ⟨Or.inr h, fun hu ↦ hu.elim
                      (Finset.disjoint_right.mp hdAB h) (Finset.disjoint_left.mp hdBC h)⟩
                have hD2 : (A ∪ C) \ (A ∪ B) = C := by
                  ext t; simp only [Finset.mem_sdiff, Finset.mem_union]
                  constructor
                  · rintro ⟨h | h, hn⟩
                    · exact absurd (Or.inl h) hn
                    · exact h
                  · intro h; exact ⟨Or.inr h, fun hu ↦ hu.elim
                      (Finset.disjoint_right.mp hdAC h) (Finset.disjoint_right.mp hdBC h)⟩
                have hne1 : (A ∪ B).Nonempty := Finset.card_pos.mp
                  (by rw [Finset.card_union_of_disjoint hdAB, hAc, hBc]; omega)
                have hne2 : (A ∪ C).Nonempty := Finset.card_pos.mp
                  (by rw [Finset.card_union_of_disjoint hdAC, hAc, hCc]; omega)
                refine ⟨(A ∪ B, A ∪ C), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
                      (Finset.union_subset hAU (hBU.trans Finset.sdiff_subset)), hne1⟩,
                   Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
                      (Finset.union_subset hAU (hCU.trans Finset.sdiff_subset)), hne2⟩⟩,
                  by rw [hI, hAc], by rw [hD1, hBc], by rw [hD2, hCc]⟩, by simp [hI, hD1, hD2]⟩
          _ = ∑ A ∈ U.powersetCard a, ∑ B ∈ (U \ A).powersetCard b,
                ((U \ (A ∪ B)).powersetCard c).card := by simp [Finset.card_sigma]
      rw [hbij]
      calc _ = ∑ A ∈ U.powersetCard a, ∑ B ∈ (U \ A).powersetCard b, (k - a - b).choose c := by
              refine Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun B hB ↦ ?_
              rcases Finset.mem_powersetCard.mp hA with ⟨hAU, hAc⟩
              rcases Finset.mem_powersetCard.mp hB with ⟨hBU, hBc⟩
              have hdAB : Disjoint A B := Finset.disjoint_left.mpr fun t h1 h2 ↦
                (Finset.mem_sdiff.mp (hBU h2)).2 h1
              rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset
                (Finset.union_subset hAU (hBU.trans Finset.sdiff_subset)),
                Finset.card_union_of_disjoint hdAB, Finset.card_range, hAc, hBc]
              congr 1; omega
        _ = ∑ A ∈ U.powersetCard a, (k - a).choose b * (k - a - b).choose c := by
              refine Finset.sum_congr rfl fun A hA ↦ ?_
              rcases Finset.mem_powersetCard.mp hA with ⟨hAU, hAc⟩
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_sdiff_of_subset hAU,
                Finset.card_range, hAc, smul_eq_mul]
        _ = k.choose a * (k - a).choose b * (k - a - b).choose c := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, smul_eq_mul]; ring
    rw [hcnt]
    have hmul : k.choose a * (k - a).choose b * (k - a - b).choose c *
        (a.factorial * b.factorial * c.factorial * (k - (a + b + c)).factorial) = k.factorial := by
      have hc1 := Nat.choose_mul_factorial_mul_factorial (show a ≤ k by omega)
      have hc2 := Nat.choose_mul_factorial_mul_factorial (show b ≤ k - a by omega)
      have hc3 := Nat.choose_mul_factorial_mul_factorial (show c ≤ k - a - b by omega)
      rw [show k - a - b - c = k - (a + b + c) by omega] at hc3
      calc k.choose a * (k - a).choose b * (k - a - b).choose c *
              (a.factorial * b.factorial * c.factorial * (k - (a + b + c)).factorial)
          = k.choose a * a.factorial * ((k - a).choose b * b.factorial *
              ((k - a - b).choose c * c.factorial * (k - (a + b + c)).factorial)) := by ring
        _ = k.choose a * a.factorial * ((k - a).choose b * b.factorial * (k - a - b).factorial) := by rw [hc3]
        _ = k.choose a * a.factorial * (k - a).factorial := by rw [hc2]
        _ = k.factorial := hc1
    have hden_pos : (0 : ℝ) < (a.factorial : ℝ) * (b.factorial : ℝ) *
        (c.factorial : ℝ) * ((k - (a + b + c)).factorial : ℝ) := by positivity
    rw [eq_div_iff hden_pos.ne']
    exact_mod_cast hmul
  have hdisj : (idx : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint fiber := fun x _ y _ hne ↦
    Finset.disjoint_left.mpr fun p h1 h2 ↦ hne <| by
      rcases (Finset.mem_filter.mp h1).2 with ⟨a1, b1, c1⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨a2, b2, c2⟩
      exact Prod.ext (a1.symm.trans a2) (Prod.ext (b1.symm.trans b2) (c1.symm.trans c2))
  have hsub : idx.biUnion fiber ⊆ pairs := fun p hp ↦ by
    obtain ⟨_, _, hp⟩ := Finset.mem_biUnion.mp hp; exact (Finset.mem_filter.mp hp).1
  calc ∑ x ∈ idx, (k.factorial : ℝ) / ((x.1.factorial : ℝ) * (x.2.1.factorial : ℝ) *
            (x.2.2.factorial : ℝ) * ((k - (x.1 + x.2.1 + x.2.2)).factorial : ℝ))
      = ∑ x ∈ idx, ((fiber x).card : ℝ) := Finset.sum_congr rfl fun x hx ↦ (hcard_fiber x hx).symm
    _ = ((idx.biUnion fiber).card : ℝ) := by exact_mod_cast (Finset.card_biUnion hdisj).symm
    _ ≤ (pairs.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub

private lemma chebyshev_ratio_bound {M η₁ ε₀ φm E1 E2 err err₁ W : ℝ} {k : ℕ}
    (hW_pos : 0 < W) (hφ_pos : 0 < φm) (h2k_sub_pos : 0 < (2 : ℝ) ^ k - 1)
    (hδ_nn : 0 ≤ err₁ - err) (herr_nn : 0 ≤ err)
    (hε_pos : 0 < ε₀) (hε_le : ε₀ ≤ 1 / 8)
    (hM_eq : M = ((2 : ℝ) ^ k - 1) / φm)
    (hη1_eq : η₁ = (2 : ℝ) ^ k * err₁ / W)
    (hη1_le : η₁ ≤ M / 8)
    (hE1_lo : (1 - 2 * ε₀) * ((2 : ℝ) ^ k - 1) / φm - ((2 : ℝ) ^ k - 1) * (err₁ / W) ≤ E1)
    (hE2_le : E2 ≤ E1 + (1 + 2 * ε₀) * ((1 / φm + err / W) ^ 2) * ((2 : ℝ) ^ k - 1) ^ 2) :
    0 < E1 ∧
    (E2 - E1 ^ 2) / E1 ^ 2 ≤
      4 * φm / ((2 : ℝ) ^ k - 1) + 40 * ε₀ +
        24 * φm * ((2 : ℝ) ^ k * err₁ / W) / ((2 : ℝ) ^ k - 1) +
        8 * φm ^ 2 * ((2 : ℝ) ^ k * err₁ / W) ^ 2 / ((2 : ℝ) ^ k - 1) ^ 2 := by
  have hM_pos : 0 < M := by rw [hM_eq]; exact div_pos h2k_sub_pos hφ_pos
  have herr1_nn : 0 ≤ err₁ := by linarith
  have hη1_nn : 0 ≤ η₁ := by rw [hη1_eq]; positivity
  have hsub_err : ((2 : ℝ) ^ k - 1) * (err₁ / W) ≤ η₁ := by
    rw [hη1_eq]
    calc ((2 : ℝ) ^ k - 1) * (err₁ / W)
        = ((2 : ℝ) ^ k - 1) * err₁ / W := by ring
      _ ≤ (2 : ℝ) ^ k * err₁ / W := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) herr1_nn) hW_pos.le
  have hlo2 : (1 - 2 * ε₀) * M - η₁ ≤ E1 := by
    have heq : (1 - 2 * ε₀) * M = (1 - 2 * ε₀) * ((2 : ℝ) ^ k - 1) / φm := by rw [hM_eq]; ring
    linarith [hE1_lo, hsub_err, heq]
  have hE1_ge : (1 / 2) * M ≤ E1 := by
    have h34 : (3 / 4) * M ≤ (1 - 2 * ε₀) * M :=
      mul_le_mul_of_nonneg_right (by linarith) hM_pos.le
    linarith [h34, hη1_le, hlo2, hM_pos]
  have hE1_pos : 0 < E1 := lt_of_lt_of_le (by linarith) hE1_ge
  refine ⟨hE1_pos, ?_⟩
  have hE1_sq_lo : (1 - 2 * ε₀) ^ 2 * M ^ 2 - 2 * M * η₁ ≤ E1 ^ 2 := by
    have hlhs_nn : 0 ≤ (1 - 2 * ε₀) * M - η₁ := by
      have h34 : (3 / 4) * M ≤ (1 - 2 * ε₀) * M :=
        mul_le_mul_of_nonneg_right (by linarith) hM_pos.le
      linarith [h34, hη1_le, hM_pos]
    have hsq := pow_le_pow_left₀ hlhs_nn hlo2 2
    have hdrop : 0 ≤ 4 * ε₀ * M * η₁ + η₁ ^ 2 := by positivity
    have hexp : ((1 - 2 * ε₀) * M - η₁) ^ 2 =
        (1 - 2 * ε₀) ^ 2 * M ^ 2 - 2 * M * η₁ + (4 * ε₀ * M * η₁ + η₁ ^ 2) := by ring
    linarith [hsq, hdrop, hexp]
  have hE2_hi : E2 ≤ E1 + (1 + 2 * ε₀) * (M + η₁) ^ 2 := by
    have h1 : (1 / φm + err / W) * ((2 : ℝ) ^ k - 1) ≤ M + η₁ := by
      have heq : (1 / φm + err / W) * ((2 : ℝ) ^ k - 1) = M + ((2 : ℝ) ^ k - 1) * (err / W) := by
        rw [hM_eq]; ring
      have h2 : ((2 : ℝ) ^ k - 1) * (err / W) ≤ ((2 : ℝ) ^ k - 1) * (err₁ / W) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hW_pos.le) h2k_sub_pos.le
      linarith [heq, h2, hsub_err]
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    have hE2' : E2 ≤ E1 + (1 + 2 * ε₀) * (((1 / φm + err / W) * ((2 : ℝ) ^ k - 1)) ^ 2) := by
      linarith [hE2_le, show (1 + 2 * ε₀) * (((1 / φm + err / W) * ((2 : ℝ) ^ k - 1)) ^ 2) =
        (1 + 2 * ε₀) * (1 / φm + err / W) ^ 2 * ((2 : ℝ) ^ k - 1) ^ 2 by ring]
    calc E2 ≤ E1 + (1 + 2 * ε₀) * (((1 / φm + err / W) * ((2 : ℝ) ^ k - 1)) ^ 2) := hE2'
      _ ≤ E1 + (1 + 2 * ε₀) * (M + η₁) ^ 2 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hvar_hi : E2 - E1 ^ 2 ≤ E1 + 10 * ε₀ * M ^ 2 + 6 * M * η₁ + 2 * η₁ ^ 2 := by
    have hdiff : (1 + 2 * ε₀) * (M + η₁) ^ 2 - (1 - 2 * ε₀) ^ 2 * M ^ 2 =
        (6 * ε₀ - 4 * ε₀ ^ 2) * M ^ 2 + (2 + 4 * ε₀) * M * η₁ + (1 + 2 * ε₀) * η₁ ^ 2 := by ring
    have hc1 : 0 ≤ (4 * ε₀ + 4 * ε₀ ^ 2) * M ^ 2 := by positivity
    have hc2 : 0 ≤ (2 - 4 * ε₀) * M * η₁ :=
      mul_nonneg (mul_nonneg (by linarith) hM_pos.le) hη1_nn
    have hc3 : 0 ≤ (1 - 2 * ε₀) * η₁ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith [hE2_hi, hE1_sq_lo, hdiff, hc1, hc2, hc3]
  have hE1_sq_ge : M ^ 2 / 4 ≤ E1 ^ 2 := by nlinarith [hE1_ge, hM_pos]
  have hdiv_final : (E2 - E1 ^ 2) / E1 ^ 2 ≤
      4 * φm / ((2 : ℝ) ^ k - 1) + 40 * ε₀ + 24 * η₁ / M + 8 * (η₁ / M) ^ 2 := by
    calc (E2 - E1 ^ 2) / E1 ^ 2
        = 1 / E1 + (E2 - E1 ^ 2 - E1) / E1 ^ 2 := by field_simp [hE1_pos.ne']; ring
      _ ≤ 1 / ((1 / 2) * M) + (10 * ε₀ * M ^ 2 + 6 * M * η₁ + 2 * η₁ ^ 2) / (M ^ 2 / 4) := by
          refine add_le_add (one_div_le_one_div_of_le (by linarith) hE1_ge) ?_
          exact div_le_div₀ (by positivity) (by linarith [hvar_hi]) (by positivity) hE1_sq_ge
      _ ≤ 4 * φm / ((2 : ℝ) ^ k - 1) + 40 * ε₀ + 24 * η₁ / M + 8 * (η₁ / M) ^ 2 := by
          have h1 : 1 / ((1 / 2) * M) = 2 * φm / ((2 : ℝ) ^ k - 1) := by
            rw [hM_eq]; field_simp [hφ_pos.ne', h2k_sub_pos.ne']
          have h2 : (10 * ε₀ * M ^ 2 + 6 * M * η₁ + 2 * η₁ ^ 2) / (M ^ 2 / 4) =
              40 * ε₀ + 24 * η₁ / M + 8 * (η₁ / M) ^ 2 := by field_simp [hM_pos.ne']; ring
          have h3 : 0 ≤ 2 * φm / ((2 : ℝ) ^ k - 1) := by positivity
          rw [h1, h2, show 4 * φm / ((2 : ℝ) ^ k - 1) =
            2 * φm / ((2 : ℝ) ^ k - 1) + 2 * φm / ((2 : ℝ) ^ k - 1) by ring]
          linarith [h3]
  have heq_f : 24 * φm * ((2 : ℝ) ^ k * err₁ / W) / ((2 : ℝ) ^ k - 1) = 24 * η₁ / M := by
    rw [hη1_eq, hM_eq]; field_simp [hφ_pos.ne', h2k_sub_pos.ne']
  have heq_f2 : 8 * φm ^ 2 * ((2 : ℝ) ^ k * err₁ / W) ^ 2 / ((2 : ℝ) ^ k - 1) ^ 2 =
      8 * (η₁ / M) ^ 2 := by
    rw [hη1_eq, hM_eq]; field_simp [hφ_pos.ne', h2k_sub_pos.ne']
  rw [heq_f, heq_f2]; exact hdiv_final

private lemma chebyshev_zero_prob_le {α : Type*} [DecidableEq α]
    (s : Finset α) (wt f : α → ℝ) (hwt : ∀ x ∈ s, 0 ≤ wt x)
    (hZ_pos : 0 < ∑ x ∈ s, wt x)
    (hE1_pos : 0 < (∑ x ∈ s, wt x * f x) / ∑ x ∈ s, wt x) :
    let Z := ∑ x ∈ s, wt x
    let E1 := (∑ x ∈ s, wt x * f x) / Z
    let E2 := (∑ x ∈ s, wt x * (f x) ^ 2) / Z
    (∑ x ∈ s.filter (fun x ↦ f x = 0), wt x) / Z ≤ (E2 - E1 ^ 2) / E1 ^ 2 := by
  intro Z E1 E2
  have hvar : E2 - E1 ^ 2 = (∑ x ∈ s, wt x * (f x - E1) ^ 2) / Z := by
    have hexp : ∑ x ∈ s, wt x * (f x - E1) ^ 2 =
        (∑ x ∈ s, wt x * (f x) ^ 2) - 2 * E1 * (∑ x ∈ s, wt x * f x) + E1 ^ 2 * Z := by
      calc _ = ∑ x ∈ s, (wt x * (f x) ^ 2 - 2 * E1 * (wt x * f x) + E1 ^ 2 * wt x) :=
                Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp]; dsimp [Z, E1, E2]; field_simp [hZ_pos.ne']; ring
  rw [hvar, div_le_div_iff₀ hZ_pos (pow_pos hE1_pos 2), div_mul_eq_mul_div, le_div_iff₀ hZ_pos]
  have h1 : E1 ^ 2 * ∑ x ∈ s.filter (fun x ↦ f x = 0), wt x ≤
      ∑ x ∈ s.filter (fun x ↦ f x = 0), wt x * (f x - E1) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2]; ring_nf; exact le_rfl
  have h2 : ∑ x ∈ s.filter (fun x ↦ f x = 0), wt x * (f x - E1) ^ 2 ≤
      ∑ x ∈ s, wt x * (f x - E1) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x hx _ ↦
      mul_nonneg (hwt x hx) (sq_nonneg _)
  have h12 := h1.trans h2
  calc (∑ x ∈ s.filter (fun x ↦ f x = 0), wt x) * E1 ^ 2 * Z
      = (E1 ^ 2 * ∑ x ∈ s.filter (fun x ↦ f x = 0), wt x) * Z := by ring
    _ ≤ (∑ x ∈ s, wt x * (f x - E1) ^ 2) * Z := mul_le_mul_of_nonneg_right h12 hZ_pos.le

private lemma off_diag_pair_sum_le {m k : ℕ} (hm : 2 ≤ m)
    {P_all : Finset ℕ} {w : ℕ → ℝ} {B_ap : ℝ}
    (hP_cop : ∀ p ∈ P_all, p.Coprime m)
    (hw_nn : ∀ p ∈ P_all, 0 ≤ w p) (hB_nn : 0 ≤ B_ap)
    (hAP_le : ∀ r : ℕ, r.Coprime m →
      ∑ q ∈ P_all.filter (fun q ↦ q % m = r % m), w q ≤ B_ap) :
    let W := ∑ p ∈ P_all, w p
    ∑ P ∈ P_all.powersetCard k, (∏ p ∈ P, w p) *
        ((((P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m)) ×ˢ
           (P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m))).filter
           (fun p ↦ p.1 ≠ p.2)).card : ℝ) ≤
      ∑ t ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
        (fun t ↦ 1 ≤ t.1 + t.2.1 ∧ 1 ≤ t.1 + t.2.2 ∧ t.1 + t.2.1 + t.2.2 ≤ k),
        B_ap ^ 2 * W ^ (k - 2) /
          ((t.1.factorial : ℝ) * (t.2.1.factorial : ℝ) * (t.2.2.factorial : ℝ) *
            ((k - (t.1 + t.2.1 + t.2.2)).factorial : ℝ)) := by
  classical
  intro W
  let goodP (X Y Z : Finset ℕ) : Prop :=
    ((∏ p ∈ X, p) * (∏ p ∈ Y, p)) % m = 1 % m ∧ ((∏ p ∈ X, p) * (∏ p ∈ Z, p)) % m = 1 % m
  let Tsum (x y z : ℕ) : ℝ :=
    ∑ X ∈ P_all.powersetCard x, ∑ Y ∈ (P_all \ X).powersetCard y,
      ∑ Z ∈ (P_all \ (X ∪ Y)).powersetCard z,
        if goodP X Y Z then
          (∏ p ∈ X ∪ Y ∪ Z, w p) * elemSym w (P_all \ (X ∪ Y ∪ Z)) (k - (x + y + z))
        else 0
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hw_nn
  let idx := (Finset.range (k + 1) ×ˢ Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
    (fun t ↦ 1 ≤ t.1 + t.2.1 ∧ 1 ≤ t.1 + t.2.2 ∧ t.1 + t.2.1 + t.2.2 ≤ k)
  let allPairs : Finset (Finset ℕ × Finset ℕ) :=
    ((P_all.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m)) ×ˢ
     (P_all.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m))).filter
    (fun p ↦ p.1 ≠ p.2 ∧ (p.1 ∪ p.2).card ≤ k)
  have hswap2 : ∑ P ∈ P_all.powersetCard k, (∏ p ∈ P, w p) *
        ((((P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m)) ×ˢ
           (P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m))).filter
           (fun p ↦ p.1 ≠ p.2)).card : ℝ) =
      ∑ q ∈ allPairs, (∏ p ∈ q.1 ∪ q.2, w p) * elemSym w (P_all \ (q.1 ∪ q.2)) (k - (q.1 ∪ q.2).card) := by
    have h1 : ∀ P ∈ P_all.powersetCard k,
        (∏ p ∈ P, w p) *
          ((((P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m)) ×ˢ
             (P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m))).filter
             (fun p ↦ p.1 ≠ p.2)).card : ℝ) =
        ∑ q ∈ allPairs, if q.1 ∪ q.2 ⊆ P then ∏ p ∈ P, w p else 0 := by
      intro P hP
      rcases Finset.mem_powersetCard.mp hP with ⟨hPT, hPcard⟩
      rw [← Finset.sum_filter]
      have hf : allPairs.filter (fun q ↦ q.1 ∪ q.2 ⊆ P) =
          ((P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m)) ×ˢ
           (P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m))).filter
          (fun p ↦ p.1 ≠ p.2) := by
        ext ⟨S₁, S₂⟩; simp only [allPairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_powerset, Finset.union_subset_iff]
        constructor
        · rintro ⟨⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, hne, _⟩, hs1, hs2⟩
          exact ⟨⟨⟨hs1, h1⟩, ⟨hs2, h2⟩⟩, hne⟩
        · rintro ⟨⟨⟨hs1, h1⟩, ⟨hs2, h2⟩⟩, hne⟩
          exact ⟨⟨⟨⟨hs1.trans hPT, h1⟩, ⟨hs2.trans hPT, h2⟩⟩, hne,
            (Finset.card_le_card (Finset.union_subset hs1 hs2)).trans_eq hPcard⟩, hs1, hs2⟩
      rw [hf, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hsub : q.1 ∪ q.2 ⊆ P_all := by
      rcases Finset.mem_filter.mp hq with ⟨hprod, _⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      exact Finset.union_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1)
    rw [← Finset.sum_filter]; dsimp [elemSym]; rw [Finset.mul_sum]; symm
    refine Finset.sum_bij (fun U _ ↦ (q.1 ∪ q.2) ∪ U) ?_ ?_ ?_ ?_
    · intro U hU
      rcases Finset.mem_powersetCard.mp hU with ⟨hUT, hUc⟩
      have hd : Disjoint (q.1 ∪ q.2) U := Finset.disjoint_left.mpr fun p h1 h2 ↦
        (Finset.mem_sdiff.mp (hUT h2)).2 h1
      have hle : (q.1 ∪ q.2).card ≤ k := (Finset.mem_filter.mp hq).2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset hsub (hUT.trans Finset.sdiff_subset),
          by rw [Finset.card_union_of_disjoint hd, hUc]; omega⟩, Finset.subset_union_left⟩
    · intro U₁ h1 U₂ h2 heq
      have hd1 : Disjoint (q.1 ∪ q.2) U₁ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp h1).1 hp2)).2 hp1
      have hd2 : Disjoint (q.1 ∪ q.2) U₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp h2).1 hp2)).2 hp1
      have hsd : ∀ (U : Finset ℕ), Disjoint (q.1 ∪ q.2) U → ((q.1 ∪ q.2) ∪ U) \ (q.1 ∪ q.2) = U :=
        fun U hd ↦ by
          ext p; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_left hn,
            fun hp ↦ ⟨Or.inr hp, fun hu ↦ Finset.disjoint_right.mp hd hp (Finset.mem_union.mpr hu)⟩⟩
      have := congrArg (fun X ↦ X \ (q.1 ∪ q.2)) heq
      rwa [hsd U₁ hd1, hsd U₂ hd2] at this
    · intro P hP
      rcases Finset.mem_filter.mp hP with ⟨hPc, hsubP⟩
      rcases Finset.mem_powersetCard.mp hPc with ⟨hPT, hPcard⟩
      exact ⟨P \ (q.1 ∪ q.2), Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset_sdiff hPT Finset.Subset.rfl, by rw [Finset.card_sdiff_of_subset hsubP, hPcard]⟩,
        Finset.union_sdiff_of_subset hsubP⟩
    · intro U hU
      have hd : Disjoint (q.1 ∪ q.2) U := Finset.disjoint_left.mpr fun p h1 h2 ↦
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hU).1 h2)).2 h1
      rw [Finset.prod_union hd]
  rw [hswap2]
  let fcard (q : Finset ℕ × Finset ℕ) : ℕ × ℕ × ℕ :=
    ((q.1 ∩ q.2).card, (q.1 \ q.2).card, (q.2 \ q.1).card)
  have hmaps : ∀ q ∈ allPairs, fcard q ∈ idx := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hprod, _, hle⟩
    rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
    have hne1 : 0 < q.1.card := Finset.card_pos.mpr (Finset.mem_filter.mp h1).2.1
    have hne2 : 0 < q.2.card := Finset.card_pos.mpr (Finset.mem_filter.mp h2).2.1
    have heq1 : (q.1 ∩ q.2).card + (q.1 \ q.2).card = q.1.card := by
      rw [← Finset.card_union_of_disjoint (finset_disjoint_inter_sdiff q.1 q.2),
        finset_inter_union_sdiff]
    have heq2 : (q.1 ∩ q.2).card + (q.2 \ q.1).card = q.2.card := by
      have : q.1 ∩ q.2 = q.2 ∩ q.1 := Finset.inter_comm _ _
      rw [this, ← Finset.card_union_of_disjoint (finset_disjoint_inter_sdiff q.2 q.1),
        finset_inter_union_sdiff]
    have hequ : (q.1 ∩ q.2).card + (q.1 \ q.2).card + (q.2 \ q.1).card = (q.1 ∪ q.2).card := by
      have hdisj : Disjoint q.1 (q.2 \ q.1) := Finset.disjoint_sdiff
      have hun : q.1 ∪ (q.2 \ q.1) = q.1 ∪ q.2 := finset_union_sdiff_self q.1 q.2
      rw [heq1, ← Finset.card_union_of_disjoint hdisj, hun]
    dsimp only [fcard]
    have ha_lt : (q.1 ∩ q.2).card < k + 1 := by linarith [hequ, hle]
    have hb_lt : (q.1 \ q.2).card < k + 1 := by linarith [hequ, hle]
    have hc_lt : (q.2 \ q.1).card < k + 1 := by linarith [hequ, hle]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ha_lt, Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hb_lt, Finset.mem_range.mpr hc_lt⟩⟩,
      by linarith [heq1, hne1], by linarith [heq2, hne2], by linarith [hequ, hle]⟩
  have hgroup : ∑ q ∈ allPairs, (∏ p ∈ q.1 ∪ q.2, w p) * elemSym w (P_all \ (q.1 ∪ q.2)) (k - (q.1 ∪ q.2).card) =
      ∑ t ∈ idx, ∑ q ∈ allPairs.filter (fun q ↦ fcard q = t),
        (∏ p ∈ q.1 ∪ q.2, w p) * elemSym w (P_all \ (q.1 ∪ q.2)) (k - (q.1 ∪ q.2).card) := by
    rw [← Finset.sum_biUnion (fun t₁ _ t₂ _ hne ↦ Finset.disjoint_left.mpr fun q h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext q; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hq ↦ ⟨fcard q, hmaps q hq, hq, rfl⟩, fun ⟨_, _, hq, _⟩ ↦ hq⟩
  rw [hgroup]
  refine Finset.sum_le_sum fun ⟨a, b, c⟩ ht ↦ ?_
  rcases Finset.mem_filter.mp ht with ⟨_, h1ab, h1ac, hsum_le⟩
  have hfib_le_T : ∀ (x y z : ℕ), 1 ≤ y → 1 ≤ z → x + y + z ≤ k →
      Tsum x y z ≤ B_ap ^ 2 * W ^ (k - 2) /
        ((x.factorial : ℝ) * (y.factorial : ℝ) * (z.factorial : ℝ) *
          ((k - (x + y + z)).factorial : ℝ)) :=
    fun x y z hy hz hxyz ↦ triple_congruence_sum_le (by omega) hy hz hxyz hP_cop hw_nn hB_nn hAP_le
  have hmap_case : ∀ (f_inj : Finset ℕ × Finset ℕ → Finset ℕ × Finset ℕ × Finset ℕ) (x y z : ℕ),
      (∀ q ∈ allPairs.filter (fun q ↦ fcard q = (a, b, c)),
        let t := f_inj q
        t.1 ∈ P_all.powersetCard x ∧ t.2.1 ∈ (P_all \ t.1).powersetCard y ∧
        t.2.2 ∈ (P_all \ (t.1 ∪ t.2.1)).powersetCard z ∧
        goodP t.1 t.2.1 t.2.2 ∧ t.1 ∪ t.2.1 ∪ t.2.2 = q.1 ∪ q.2) →
      Set.InjOn f_inj (allPairs.filter (fun q ↦ fcard q = (a, b, c)) : Set _) →
      x + y + z = a + b + c →
      (∑ q ∈ allPairs.filter (fun q ↦ fcard q = (a, b, c)),
        (∏ p ∈ q.1 ∪ q.2, w p) * elemSym w (P_all \ (q.1 ∪ q.2)) (k - (q.1 ∪ q.2).card)) ≤
      Tsum x y z := by
    intro f_inj x y z hprop hinj hxyz_eq
    let S_emb := (allPairs.filter (fun q ↦ fcard q = (a, b, c))).image f_inj
    let tgt : Finset (Σ _X : Finset ℕ, Σ _Y : Finset ℕ, Finset ℕ) :=
      (P_all.powersetCard x).sigma fun X ↦
        ((P_all \ X).powersetCard y).sigma fun Y ↦ (P_all \ (X ∪ Y)).powersetCard z
    have hT_eq : Tsum x y z = ∑ s ∈ tgt,
        if goodP s.1 s.2.1 s.2.2 then
          (∏ p ∈ s.1 ∪ s.2.1 ∪ s.2.2, w p) *
            elemSym w (P_all \ (s.1 ∪ s.2.1 ∪ s.2.2)) (k - (x + y + z))
        else 0 := by
      dsimp [Tsum, tgt]; rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      rw [Finset.sum_sigma]
    rw [hT_eq]
    let f_sig (q : Finset ℕ × Finset ℕ) : (_ : Finset ℕ) × (_ : Finset ℕ) × Finset ℕ :=
      ⟨(f_inj q).1, (f_inj q).2.1, (f_inj q).2.2⟩
    have hinj_sig : Set.InjOn f_sig (allPairs.filter (fun q ↦ fcard q = (a, b, c)) : Set _) :=
      fun q1 h1 q2 h2 heq ↦ hinj h1 h2 <| by
        have e1 := congrArg Sigma.fst heq
        have hr := eq_of_heq (Sigma.mk.inj heq).2
        have e2 := congrArg Sigma.fst hr
        have e3 := eq_of_heq (Sigma.mk.inj hr).2
        exact Prod.ext e1 (Prod.ext e2 e3)
    have hsum_img : ∑ q ∈ allPairs.filter (fun q ↦ fcard q = (a, b, c)),
          (∏ p ∈ q.1 ∪ q.2, w p) * elemSym w (P_all \ (q.1 ∪ q.2)) (k - (q.1 ∪ q.2).card) =
        ∑ s ∈ (allPairs.filter (fun q ↦ fcard q = (a, b, c))).image f_sig,
          if goodP s.1 s.2.1 s.2.2 then
            (∏ p ∈ s.1 ∪ s.2.1 ∪ s.2.2, w p) *
              elemSym w (P_all \ (s.1 ∪ s.2.1 ∪ s.2.2)) (k - (x + y + z))
          else 0 := by
      rw [Finset.sum_image hinj_sig]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      obtain ⟨h1, h2, h3, hgp, hu⟩ := hprop q hq
      have hd1 : Disjoint (f_inj q).1 (f_inj q).2.1 := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp h2).1 hp2)).2 hp1
      have hd2 : Disjoint ((f_inj q).1 ∪ (f_inj q).2.1) (f_inj q).2.2 :=
        Finset.disjoint_left.mpr fun p hp1 hp2 ↦
          (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp h3).1 hp2)).2 hp1
      have hcard : (q.1 ∪ q.2).card = x + y + z := by
        rw [← hu, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
          (Finset.mem_powersetCard.mp h1).2, (Finset.mem_powersetCard.mp h2).2,
          (Finset.mem_powersetCard.mp h3).2]
      simp only [f_sig, hgp, ↓reduceIte, hu, hcard]
    rw [hsum_img]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) fun s hs _ ↦ ?_
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨h1, h2, h3, _, _⟩ := hprop q hq
      exact Finset.mem_sigma.mpr ⟨h1, Finset.mem_sigma.mpr ⟨h2, h3⟩⟩
    · split_ifs
      · rcases Finset.mem_sigma.mp hs with ⟨h1, h23⟩
        rcases Finset.mem_sigma.mp h23 with ⟨h2, h3⟩
        have hsub : s.1 ∪ s.2.1 ∪ s.2.2 ⊆ P_all :=
          Finset.union_subset (Finset.union_subset (Finset.mem_powersetCard.mp h1).1
            ((Finset.mem_powersetCard.mp h2).1.trans Finset.sdiff_subset))
            ((Finset.mem_powersetCard.mp h3).1.trans Finset.sdiff_subset)
        exact mul_nonneg (Finset.prod_nonneg fun p hp ↦ hw_nn p (hsub hp))
          (elemSym_nonneg (fun p hp ↦ hw_nn p (Finset.sdiff_subset hp)) _)
      · exact le_rfl
  -- Split on whether `b = 0`, `c = 0`, or both `≥ 1`!
  by_cases hb0 : b = 0
  · subst hb0
    have ha1 : 1 ≤ a := by linarith [h1ab]
    by_cases hc0 : c = 0
    · subst hc0
      have hem : allPairs.filter (fun q ↦ fcard q = (a, 0, 0)) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ by
          have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
          have hfb : q.1 \ q.2 = ∅ := Finset.card_eq_zero.mp (congrArg (fun x ↦ x.2.1) (Finset.mem_filter.mp hq).2)
          have hfc' : q.2 \ q.1 = ∅ := Finset.card_eq_zero.mp (congrArg (fun x ↦ x.2.2) (Finset.mem_filter.mp hq).2)
          exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hfb)
            (Finset.sdiff_eq_empty_iff_subset.mp hfc'))
      rw [hem, Finset.sum_empty]; positivity
    have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
    have hle := hmap_case (fun q ↦ (∅, q.1 ∩ q.2, q.2 \ q.1)) 0 a c
      (fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqA, hfc⟩
        rcases Finset.mem_filter.mp hqA with ⟨hprod, _, _⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        have h1U := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
        have h2U := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
        have h1m := (Finset.mem_filter.mp h1).2.2
        have h2m := (Finset.mem_filter.mp h2).2.2
        have hfa : (q.1 ∩ q.2).card = a := congrArg Prod.fst hfc
        have hfb : (q.1 \ q.2).card = 0 := congrArg (fun x ↦ x.2.1) hfc
        have hfc' : (q.2 \ q.1).card = c := congrArg (fun x ↦ x.2.2) hfc
        have hd0 : q.1 \ q.2 = ∅ := Finset.card_eq_zero.mp hfb
        have hq1_eq : q.1 ∩ q.2 = q.1 := by
          rw [← finset_inter_union_sdiff q.1 q.2, hd0, Finset.union_empty,
            Finset.inter_assoc, Finset.inter_self]
        have hprod_2 : (∏ p ∈ q.1 ∩ q.2, p) * (∏ p ∈ q.2 \ q.1, p) = ∏ p ∈ q.2, p := by
          rw [Finset.inter_comm, ← Finset.prod_union (finset_disjoint_inter_sdiff q.2 q.1),
            finset_inter_union_sdiff]
        have hmod_Z : (∏ p ∈ q.2 \ q.1, p) % m = 1 % m := by
          have hcop1 : (∏ p ∈ q.1 ∩ q.2, p).Coprime m :=
            Nat.Coprime.prod_left fun p hp ↦ hP_cop p (h1U (Finset.mem_inter.mp hp).1)
          have hcong : (∏ p ∈ q.1 ∩ q.2, p) * (∏ p ∈ q.2 \ q.1, p) ≡ (∏ p ∈ q.1 ∩ q.2, p) * 1 [MOD m] := by
            rw [hprod_2, mul_one, hq1_eq]
            exact Nat.ModEq.trans h2m h1m.symm
          exact Nat.ModEq.cancel_left_of_coprime hcop1.symm hcong
        have hgp : goodP ∅ (q.1 ∩ q.2) (q.2 \ q.1) := by
          refine ⟨?_, ?_⟩
          · rw [Finset.prod_empty, one_mul, hq1_eq]; exact h1m
          · rw [Finset.prod_empty, one_mul]; exact hmod_Z
        have hsubX : (∅ : Finset ℕ) ∈ P_all.powersetCard 0 :=
          Finset.mem_powersetCard.mpr ⟨Finset.empty_subset _, rfl⟩
        have hsubY : q.1 ∩ q.2 ∈ (P_all \ ∅).powersetCard a :=
          Finset.mem_powersetCard.mpr ⟨by simp [Finset.inter_subset_left.trans h1U], hfa⟩
        have hsubZ : q.2 \ q.1 ∈ (P_all \ (∅ ∪ (q.1 ∩ q.2))).powersetCard c :=
          Finset.mem_powersetCard.mpr ⟨fun p hp ↦ Finset.mem_sdiff.mpr
            ⟨h2U (Finset.mem_sdiff.mp hp).1, fun hu ↦
              (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp (by simpa using hu)).1⟩, hfc'⟩
        have hun : (∅ : Finset ℕ) ∪ (q.1 ∩ q.2) ∪ (q.2 \ q.1) = q.1 ∪ q.2 := by
          rw [Finset.empty_union, hq1_eq, finset_union_sdiff_self]
        exact ⟨hsubX, hsubY, hsubZ, hgp, hun⟩)
      (fun q1 h1 q2 h2 heq ↦ by
        have hfb1 : (q1.1 \ q1.2).card = 0 := congrArg (fun x ↦ x.2.1) (Finset.mem_filter.mp h1).2
        have hfb2 : (q2.1 \ q2.2).card = 0 := congrArg (fun x ↦ x.2.1) (Finset.mem_filter.mp h2).2
        have hi : q1.1 ∩ q1.2 = q2.1 ∩ q2.2 := congrArg (fun x ↦ x.2.1) heq
        have hs : q1.2 \ q1.1 = q2.2 \ q2.1 := congrArg (fun x ↦ x.2.2) heq
        refine Prod.ext ?_ ?_
        · rw [← finset_inter_union_sdiff q1.1 q1.2, ← finset_inter_union_sdiff q2.1 q2.2,
            Finset.card_eq_zero.mp hfb1, Finset.card_eq_zero.mp hfb2, hi]
        · rw [Finset.inter_comm q1.1 q1.2, Finset.inter_comm q2.1 q2.2] at hi
          rw [← finset_inter_union_sdiff q1.2 q1.1, ← finset_inter_union_sdiff q2.2 q2.1, hi, hs])
      (by omega)
    calc _ ≤ Tsum 0 a c := hle
      _ ≤ B_ap ^ 2 * W ^ (k - 2) /
            (((0 : ℕ).factorial : ℝ) * (a.factorial : ℝ) * (c.factorial : ℝ) *
              ((k - (0 + a + c)).factorial : ℝ)) :=
          hfib_le_T 0 a c ha1 hc1 (by dsimp at hsum_le; omega)
      _ = _ := by
          rw [show 0 + a + c = a + 0 + c by ring, Nat.factorial_zero, Nat.cast_one]; ring
  · by_cases hc0 : c = 0
    · subst hc0
      have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      have hle := hmap_case (fun q ↦ (∅, q.1 ∩ q.2, q.1 \ q.2)) 0 a b
        (fun q hq ↦ by
          rcases Finset.mem_filter.mp hq with ⟨hqA, hfc⟩
          rcases Finset.mem_filter.mp hqA with ⟨hprod, _, _⟩
          rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
          have h1U := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
          have h2U := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
          have h1m := (Finset.mem_filter.mp h1).2.2
          have h2m := (Finset.mem_filter.mp h2).2.2
          have hfa : (q.1 ∩ q.2).card = a := congrArg Prod.fst hfc
          have hfb : (q.1 \ q.2).card = b := congrArg (fun x ↦ x.2.1) hfc
          have hfc' : (q.2 \ q.1).card = 0 := congrArg (fun x ↦ x.2.2) hfc
          have hd0 : q.2 \ q.1 = ∅ := Finset.card_eq_zero.mp hfc'
          have hq2_eq : q.1 ∩ q.2 = q.2 := by
            rw [Finset.inter_comm, ← finset_inter_union_sdiff q.2 q.1, hd0, Finset.union_empty,
              Finset.inter_assoc, Finset.inter_self]
          have hprod_1 : (∏ p ∈ q.1 ∩ q.2, p) * (∏ p ∈ q.1 \ q.2, p) = ∏ p ∈ q.1, p := by
            rw [← Finset.prod_union (finset_disjoint_inter_sdiff q.1 q.2),
              finset_inter_union_sdiff]
          have hmod_Z : (∏ p ∈ q.1 \ q.2, p) % m = 1 % m := by
            have hcop2 : (∏ p ∈ q.1 ∩ q.2, p).Coprime m :=
              Nat.Coprime.prod_left fun p hp ↦ hP_cop p (h2U (Finset.mem_inter.mp hp).2)
            have hcong : (∏ p ∈ q.1 ∩ q.2, p) * (∏ p ∈ q.1 \ q.2, p) ≡ (∏ p ∈ q.1 ∩ q.2, p) * 1 [MOD m] := by
              rw [hprod_1, mul_one, hq2_eq]
              exact Nat.ModEq.trans h1m h2m.symm
            exact Nat.ModEq.cancel_left_of_coprime hcop2.symm hcong
          have hgp : goodP ∅ (q.1 ∩ q.2) (q.1 \ q.2) := by
            refine ⟨?_, ?_⟩
            · rw [Finset.prod_empty, one_mul, hq2_eq]; exact h2m
            · rw [Finset.prod_empty, one_mul]; exact hmod_Z
          have hsubX : (∅ : Finset ℕ) ∈ P_all.powersetCard 0 :=
            Finset.mem_powersetCard.mpr ⟨Finset.empty_subset _, rfl⟩
          have hsubY : q.1 ∩ q.2 ∈ (P_all \ ∅).powersetCard a :=
            Finset.mem_powersetCard.mpr ⟨by simp [Finset.inter_subset_right.trans h2U], hfa⟩
          have hsubZ : q.1 \ q.2 ∈ (P_all \ (∅ ∪ (q.1 ∩ q.2))).powersetCard b :=
            Finset.mem_powersetCard.mpr ⟨fun p hp ↦ Finset.mem_sdiff.mpr
              ⟨h1U (Finset.mem_sdiff.mp hp).1, fun hu ↦
                (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp (by simpa using hu)).2⟩, hfb⟩
          have hun : (∅ : Finset ℕ) ∪ (q.1 ∩ q.2) ∪ (q.1 \ q.2) = q.1 ∪ q.2 := by
            rw [Finset.empty_union, hq2_eq]
            ext p; simp only [Finset.mem_union, Finset.mem_sdiff]
            refine ⟨fun h ↦ h.elim Or.inr (fun ⟨hp, _⟩ ↦ Or.inl hp), fun h ↦ ?_⟩
            rcases h with hp1 | hp2
            · rcases Classical.em (p ∈ q.2) with hp2 | hp2
              · exact Or.inl hp2
              · exact Or.inr ⟨hp1, hp2⟩
            · exact Or.inl hp2
          exact ⟨hsubX, hsubY, hsubZ, hgp, hun⟩)
        (fun q1 h1 q2 h2 heq ↦ by
          have hfc1 : (q1.2 \ q1.1).card = 0 := congrArg (fun x ↦ x.2.2) (Finset.mem_filter.mp h1).2
          have hfc2 : (q2.2 \ q2.1).card = 0 := congrArg (fun x ↦ x.2.2) (Finset.mem_filter.mp h2).2
          have hi : q1.1 ∩ q1.2 = q2.1 ∩ q2.2 := congrArg (fun x ↦ x.2.1) heq
          have hs : q1.1 \ q1.2 = q2.1 \ q2.2 := congrArg (fun x ↦ x.2.2) heq
          refine Prod.ext ?_ ?_
          · rw [← finset_inter_union_sdiff q1.1 q1.2, ← finset_inter_union_sdiff q2.1 q2.2, hi, hs]
          · rw [Finset.inter_comm q1.1 q1.2, Finset.inter_comm q2.1 q2.2] at hi
            rw [← finset_inter_union_sdiff q1.2 q1.1, ← finset_inter_union_sdiff q2.2 q2.1,
              Finset.card_eq_zero.mp hfc1, Finset.card_eq_zero.mp hfc2, hi])
        (by omega)
      calc _ ≤ Tsum 0 a b := hle
        _ ≤ B_ap ^ 2 * W ^ (k - 2) /
              (((0 : ℕ).factorial : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) *
                ((k - (0 + a + b)).factorial : ℝ)) :=
            hfib_le_T 0 a b ha1 hb1 (by dsimp at hsum_le; omega)
        _ = _ := by
            rw [show 0 + a + b = a + b + 0 by ring, Nat.factorial_zero, Nat.cast_one]; ring
    · have hb1 : 1 ≤ b := by omega
      have hc1 : 1 ≤ c := by omega
      have hle := hmap_case (fun q ↦ (q.1 ∩ q.2, q.1 \ q.2, q.2 \ q.1)) a b c
        (fun q hq ↦ by
          rcases Finset.mem_filter.mp hq with ⟨hqA, hfc⟩
          rcases Finset.mem_filter.mp hqA with ⟨hprod, _, _⟩
          rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
          have h1U := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
          have h2U := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
          have h1m := (Finset.mem_filter.mp h1).2.2
          have h2m := (Finset.mem_filter.mp h2).2.2
          have hfa : (q.1 ∩ q.2).card = a := congrArg Prod.fst hfc
          have hfb : (q.1 \ q.2).card = b := congrArg (fun x ↦ x.2.1) hfc
          have hfc' : (q.2 \ q.1).card = c := congrArg (fun x ↦ x.2.2) hfc
          have hp1 : (∏ p ∈ q.1 ∩ q.2, p) * (∏ p ∈ q.1 \ q.2, p) = ∏ p ∈ q.1, p := by
            rw [← Finset.prod_union (finset_disjoint_inter_sdiff q.1 q.2),
              finset_inter_union_sdiff]
          have hp2 : (∏ p ∈ q.1 ∩ q.2, p) * (∏ p ∈ q.2 \ q.1, p) = ∏ p ∈ q.2, p := by
            rw [Finset.inter_comm, ← Finset.prod_union (finset_disjoint_inter_sdiff q.2 q.1),
              finset_inter_union_sdiff]
          exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left.trans h1U, hfa⟩,
            Finset.mem_powersetCard.mpr ⟨fun p hp ↦ Finset.mem_sdiff.mpr
              ⟨h1U (Finset.mem_sdiff.mp hp).1, fun hi ↦
                (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hi).2⟩, hfb⟩,
            Finset.mem_powersetCard.mpr ⟨fun p hp ↦ Finset.mem_sdiff.mpr
              ⟨h2U (Finset.mem_sdiff.mp hp).1, fun hu ↦ by
                rcases Finset.mem_union.mp hu with hi | hs
                · exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hi).1
                · exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hs).1⟩, hfc'⟩,
            ⟨by rw [hp1]; exact h1m, by rw [hp2]; exact h2m⟩,
            by rw [finset_inter_union_sdiff, finset_union_sdiff_self]⟩)
        (fun q1 _ q2 _ heq ↦ by
          have hi : q1.1 ∩ q1.2 = q2.1 ∩ q2.2 := congrArg Prod.fst heq
          have hs1 : q1.1 \ q1.2 = q2.1 \ q2.2 := congrArg (fun x ↦ x.2.1) heq
          have hs2 : q1.2 \ q1.1 = q2.2 \ q2.1 := congrArg (fun x ↦ x.2.2) heq
          refine Prod.ext ?_ ?_
          · rw [← finset_inter_union_sdiff q1.1 q1.2, ← finset_inter_union_sdiff q2.1 q2.2, hi, hs1]
          · rw [Finset.inter_comm q1.1 q1.2, Finset.inter_comm q2.1 q2.2] at hi
            rw [← finset_inter_union_sdiff q1.2 q1.1, ← finset_inter_union_sdiff q2.2 q2.1, hi, hs2])
        rfl
      exact hle.trans (hfib_le_T a b c hb1 hc1 hsum_le)


/-- Slice Chebyshev bound: on a fixed `k`-slice of `P_all`, the conditional probability
that `P` contains NO nonempty subset with product `≡ 1 [MOD m]` is bounded by
`1 / E₁ + 8 * ε₀ + 8 * (2^k)^2 * (err₁ / W)^2 + 16 * (2^k)^2 * (err₁ / (W * φ(m)))`. -/
private lemma slice_zero_prob_le {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    {P_all : Finset ℕ} {δ err ε₀ : ℝ}
    (hP : ∀ p ∈ P_all, p.Prime ∧ m < p)
    (hw_le : ∀ p ∈ P_all, (1 : ℝ) / ((p : ℝ) - 1) ≤ δ)
    (hδ_nn : 0 ≤ δ) (herr_nn : 0 ≤ err)
    (hW1 : 1 ≤ ∑ p ∈ P_all, (1 : ℝ) / ((p : ℝ) - 1))
    (hε_pos : 0 < ε₀) (hε_le : ε₀ ≤ 1 / 8)
    (hε1 : (∑ p ∈ P_all, ((1 : ℝ) / ((p : ℝ) - 1)) ^ 2) / 2 * (k : ℝ) ^ 2 /
        (∑ p ∈ P_all, (1 : ℝ) / ((p : ℝ) - 1)) ^ 2 ≤ ε₀ / 2)
    (hε2 : (k : ℝ) * ((k : ℝ) + 2) * δ /
        (∑ p ∈ P_all, (1 : ℝ) / ((p : ℝ) - 1)) ≤ ε₀ / 2)
    (hAP : ∀ r : ℕ, r.Coprime m →
      |(∑ q ∈ P_all.filter (fun q ↦ q % m = r % m), (1 : ℝ) / ((q : ℝ) - 1)) -
        (∑ p ∈ P_all, (1 : ℝ) / ((p : ℝ) - 1)) / (m.totient : ℝ)| ≤ err)
    (herr_small : (2 : ℝ) ^ k * (err + (k : ℝ) * δ) / (∑ p ∈ P_all, (1 : ℝ) / ((p : ℝ) - 1)) ≤
        ((2 : ℝ) ^ k - 1) / (8 * (m.totient : ℝ))) :
    let w (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)
    let f (P : Finset ℕ) : ℝ :=
      ((P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m)).card : ℝ)
    let Zk := elemSym w P_all k
    (∑ P ∈ (P_all.powersetCard k).filter (fun P ↦ f P = 0), ∏ p ∈ P, w p) / Zk ≤
      4 * (m.totient : ℝ) / ((2 : ℝ) ^ k - 1) + 40 * ε₀ +
        24 * (m.totient : ℝ) * ((2 : ℝ) ^ k * (err + (k : ℝ) * δ) /
          (∑ p ∈ P_all, w p)) / ((2 : ℝ) ^ k - 1) +
        8 * (m.totient : ℝ) ^ 2 * ((2 : ℝ) ^ k * (err + (k : ℝ) * δ) /
          (∑ p ∈ P_all, w p)) ^ 2 / ((2 : ℝ) ^ k - 1) ^ 2 := by
  classical
  intro w f Zk
  set W := ∑ p ∈ P_all, w p
  set err₁ := err + (k : ℝ) * δ
  set φm : ℝ := (m.totient : ℝ)
  have hW_pos : 0 < W := by linarith
  have hφ_pos : 0 < φm := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have h2k_sub_pos : 0 < (2 : ℝ) ^ k - 1 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_self_pow (by omega : k ≠ 0) 2
    linarith
  have hw_nn : ∀ p ∈ P_all, 0 ≤ w p := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hP p hp).1.two_le
    exact div_nonneg zero_le_one (by linarith)
  have hP_cop : ∀ p ∈ P_all, p.Coprime m := fun p hp ↦
    (hP p hp).1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (hP p hp).2)
  have hsnd : ∀ T ⊆ P_all, (P_all \ T).card ≤ k + 2 → ∀ j ≤ k,
      (1 - ε₀) * (W ^ j / (j.factorial : ℝ)) ≤ elemSym w T j ∧
      elemSym w T j ≤ W ^ j / (j.factorial : ℝ) := fun T hT hmiss j hjk ↦
    elemSym_sandwich hT hw_nn hw_le hδ_nn hmiss hjk hW1 hε1 hε2
  have hZk_bd := hsnd P_all Finset.Subset.rfl (by simp) k le_rfl
  have hZk_pos : 0 < Zk := lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) hZk_bd.1
  have hinv_Zk_le : 1 / Zk ≤ (1 + 2 * ε₀) * (k.factorial : ℝ) / W ^ k := by
    rw [div_le_div_iff₀ hZk_pos (pow_pos hW_pos k)]
    have h1 : (1 : ℝ) ≤ (1 + 2 * ε₀) * (1 - ε₀) := by nlinarith
    calc 1 * W ^ k ≤ (1 + 2 * ε₀) * (1 - ε₀) * W ^ k :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 + 2 * ε₀) * (k.factorial : ℝ) * ((1 - ε₀) * (W ^ k / (k.factorial : ℝ))) := by
            field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
      _ ≤ (1 + 2 * ε₀) * (k.factorial : ℝ) * Zk :=
            mul_le_mul_of_nonneg_left hZk_bd.1 (by positivity)
  have hinv_Zk_ge : (k.factorial : ℝ) / W ^ k ≤ 1 / Zk := by
    rw [div_le_div_iff₀ (pow_pos hW_pos k) hZk_pos]; rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hZk_bd
    linarith [hZk_bd.2]
  set E1 := (∑ P ∈ P_all.powersetCard k, (∏ p ∈ P, w p) * f P) / Zk
  set E2 := (∑ P ∈ P_all.powersetCard k, (∏ p ∈ P, w p) * (f P) ^ 2) / Zk
  have hsum_choose : ∑ r ∈ Finset.range k,
      (1 / ((r + 1 : ℕ) : ℝ)) * (W ^ r / (r.factorial : ℝ)) *
        (W ^ (k - 1 - r) / ((k - 1 - r).factorial : ℝ)) *
        ((k.factorial : ℝ) / W ^ k) = ((2 : ℝ) ^ k - 1) / W := by
    have h1 : ∑ r ∈ Finset.range k,
        (1 / ((r + 1 : ℕ) : ℝ)) * (W ^ r / (r.factorial : ℝ)) *
          (W ^ (k - 1 - r) / ((k - 1 - r).factorial : ℝ)) *
          ((k.factorial : ℝ) / W ^ k) =
        (1 / W) * ∑ r ∈ Finset.range k, (k.choose (r + 1) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrk : r < k := Finset.mem_range.mp hr
      have hch := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ k by omega)
      have hch_r : (k.choose (r + 1) : ℝ) * ((r + 1).factorial : ℝ) *
          ((k - (r + 1)).factorial : ℝ) = (k.factorial : ℝ) := by exact_mod_cast hch
      have hpow : W ^ r * W ^ (k - 1 - r) * W = W ^ k := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      have hfr : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfkr : ((k - 1 - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [show k - (r + 1) = k - 1 - r by omega, Nat.factorial_succ r, Nat.cast_mul] at hch_r
      field_simp [hfr, hfr1, hfkr, hW_pos.ne']
      calc W ^ r * W ^ (k - 1 - r) * (k.factorial : ℝ) * W
          = (W ^ r * W ^ (k - 1 - r) * W) * (k.factorial : ℝ) := by ring
        _ = W ^ k * (k.factorial : ℝ) := by rw [hpow]
        _ = W ^ k * ((k.choose (r + 1) : ℝ) * (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) *
              ((k - 1 - r).factorial : ℝ)) := by rw [← hch_r]
        _ = _ := by ring
    have hsum_ch : ∑ r ∈ Finset.range k, (k.choose (r + 1) : ℝ) = (2 : ℝ) ^ k - 1 := by
      have htot := Nat.sum_range_choose k
      rw [Finset.sum_range_succ'] at htot
      simp only [Nat.choose_zero_right] at htot
      have htot_r : ∑ r ∈ Finset.range k, (k.choose (r + 1) : ℝ) + 1 = (2 : ℝ) ^ k := by
        exact_mod_cast htot
      linarith
    rw [h1, hsum_ch]; ring
  -- Lower bound on `E1`
  have hE1_lo : (1 - 2 * ε₀) * ((2 : ℝ) ^ k - 1) / φm - ((2 : ℝ) ^ k - 1) * (err₁ / W) ≤ E1 := by
    have hswap := sum_powersetCard_count_subsets w P_all k (fun S ↦ (∏ p ∈ S, p) % m = 1 % m)
    have hpart : P_all.powerset.filter (fun S ↦ S.Nonempty ∧ S.card ≤ k ∧ (∏ p ∈ S, p) % m = 1 % m) =
        (Finset.range k).biUnion fun r ↦
          (P_all.powersetCard (r + 1)).filter (fun S ↦ (∏ p ∈ S, p) % m = 1 % m) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsub, hne, hle, hmod⟩
        have hpos : 0 < S.card := Finset.card_pos.mpr hne
        exact ⟨S.card - 1, by omega, ⟨hsub, by omega⟩, hmod⟩
      · rintro ⟨r, hr, ⟨hsub, hcard⟩, hmod⟩
        exact ⟨hsub, Finset.card_pos.mp (by omega), by omega, hmod⟩
    have hdisj : ((Finset.range k : Set ℕ)).PairwiseDisjoint fun r ↦
        (P_all.powersetCard (r + 1)).filter (fun S ↦ (∏ p ∈ S, p) % m = 1 % m) :=
      fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun S h1 h2 ↦ by
        have c1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2
        have c2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
        omega
    have hS_sum : ∑ P ∈ P_all.powersetCard k, (∏ p ∈ P, w p) * f P =
        ∑ r ∈ Finset.range k, (1 / ((r + 1 : ℕ) : ℝ)) *
          ∑ S' ∈ P_all.powersetCard r, (∏ p ∈ S', w p) *
            ∑ q ∈ (P_all \ S').filter (fun q ↦ (∏ p ∈ insert q S', p) % m = 1 % m),
              w q * elemSym w (P_all \ insert q S') (k - 1 - r) := by
      rw [hswap, hpart, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hmul := mul_sum_powersetCard_succ_filter w P_all r
        (fun S ↦ (∏ p ∈ S, p) % m = 1 % m) (fun S ↦ elemSym w (P_all \ S) (k - S.card))
      have hne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc _ = (1 / ((r + 1 : ℕ) : ℝ)) * (((r + 1 : ℕ) : ℝ) *
              ∑ S ∈ (P_all.powersetCard (r + 1)).filter (fun S ↦ (∏ p ∈ S, p) % m = 1 % m),
                (∏ p ∈ S, w p) * elemSym w (P_all \ S) (k - S.card)) := by field_simp [hne]
        _ = (1 / ((r + 1 : ℕ) : ℝ)) * _ := by
            rw [hmul]; congr 1
            refine Finset.sum_congr rfl fun S' hS' ↦ ?_
            congr 1; refine Finset.sum_congr rfl fun q hq ↦ ?_
            have hnq : q ∉ S' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2
            rw [Finset.card_insert_of_notMem hnq, (Finset.mem_powersetCard.mp hS').2,
              show k - (r + 1) = k - 1 - r by omega]
    have hcoeff_nn : 0 ≤ max 0 (W / φm - err₁) := le_max_left _ _
    have hlo_raw : (∑ r ∈ Finset.range k,
        (1 / ((r + 1 : ℕ) : ℝ)) *
          ((1 - ε₀) * (W ^ r / (r.factorial : ℝ))) *
          (W / φm - err₁) *
          ((1 - ε₀) * (W ^ (k - 1 - r) / ((k - 1 - r).factorial : ℝ)))) ≤
        ∑ P ∈ P_all.powersetCard k, (∏ p ∈ P, w p) * f P := by
      have hWφ_nn : 0 ≤ W / φm - err₁ := by
        have h1 : err₁ / W ≤ ((2 : ℝ) ^ k - 1) / (8 * (2 : ℝ) ^ k * φm) := by
          have := herr_small
          rw [div_le_div_iff₀ hW_pos (by positivity)]
          rw [div_le_div_iff₀ hW_pos (by positivity)] at this
          nlinarith
        have h2 : err₁ / W ≤ 1 / φm := by
          refine h1.trans ?_
          rw [div_le_div_iff₀ (by positivity) hφ_pos]
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have hle : ((2 : ℝ) ^ k - 1) * φm ≤ 8 * (2 : ℝ) ^ k * φm :=
            mul_le_mul_of_nonneg_right (by linarith) hφ_pos.le
          linarith
        have : err₁ ≤ W / φm := by
          calc err₁ = (err₁ / W) * W := by field_simp [hW_pos.ne']
            _ ≤ (1 / φm) * W := mul_le_mul_of_nonneg_right h2 hW_pos.le
            _ = W / φm := by ring
        linarith
      rw [hS_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hrk : r < k := Finset.mem_range.mp hr
      rw [show (1 / ((r + 1 : ℕ) : ℝ)) * ((1 - ε₀) * (W ^ r / (r.factorial : ℝ))) *
            (W / φm - err₁) * ((1 - ε₀) * (W ^ (k - 1 - r) / ((k - 1 - r).factorial : ℝ))) =
          (1 / ((r + 1 : ℕ) : ℝ)) * (((1 - ε₀) * (W ^ r / (r.factorial : ℝ))) *
            ((W / φm - err₁) * ((1 - ε₀) * (W ^ (k - 1 - r) / ((k - 1 - r).factorial : ℝ))))) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc _ ≤ ∑ S' ∈ P_all.powersetCard r, (∏ p ∈ S', w p) *
                ((W / φm - err₁) * ((1 - ε₀) * (W ^ (k - 1 - r) / ((k - 1 - r).factorial : ℝ)))) := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right (hsnd P_all Finset.Subset.rfl (by simp) r (by omega)).1
                (mul_nonneg hWφ_nn (mul_nonneg (by linarith) (by positivity)))
        _ ≤ ∑ S' ∈ P_all.powersetCard r, (∏ p ∈ S', w p) *
              ∑ q ∈ (P_all \ S').filter (fun q ↦ (∏ p ∈ insert q S', p) % m = 1 % m),
                w q * elemSym w (P_all \ insert q S') (k - 1 - r) := by
              refine Finset.sum_le_sum fun S' hS' ↦ mul_le_mul_of_nonneg_left ?_
                (Finset.prod_nonneg fun p hp ↦ hw_nn p ((Finset.mem_powersetCard.mp hS').1 hp))
              have hS'_sub : S' ⊆ P_all := (Finset.mem_powersetCard.mp hS').1
              have hS'_card : S'.card = r := (Finset.mem_powersetCard.mp hS').2
              have hq_sum_ge : W / φm - err₁ ≤
                  ∑ q ∈ (P_all \ S').filter (fun q ↦ (∏ p ∈ insert q S', p) % m = 1 % m), w q := by
                have hcS' : (∏ p ∈ S', p).Coprime m :=
                  Nat.Coprime.prod_left fun p hp ↦ hP_cop p (hS'_sub hp)
                have hfull := (abs_le.mp (ap_mul_inv_approx (by omega) hAP hcS')).1
                have heq : P_all.filter (fun q ↦ ((∏ p ∈ S', p) * q) % m = 1 % m) \
                    (P_all \ S').filter (fun q ↦ (∏ p ∈ insert q S', p) % m = 1 % m) ⊆ S' := by
                  intro q hq
                  rcases Finset.mem_sdiff.mp hq with ⟨h1, h2⟩
                  rcases Finset.mem_filter.mp h1 with ⟨hqP, hmod⟩
                  by_contra hnq
                  exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hqP, hnq⟩,
                    by rw [Finset.prod_insert hnq, mul_comm]; exact hmod⟩)
                have hsub_s : (P_all \ S').filter (fun q ↦ (∏ p ∈ insert q S', p) % m = 1 % m) ⊆
                    P_all.filter (fun q ↦ ((∏ p ∈ S', p) * q) % m = 1 % m) := fun q hq ↦ by
                  rcases Finset.mem_filter.mp hq with ⟨hqT, hmod⟩
                  have hnq : q ∉ S' := (Finset.mem_sdiff.mp hqT).2
                  rw [Finset.prod_insert hnq, mul_comm] at hmod
                  exact Finset.mem_filter.mpr ⟨Finset.sdiff_subset hqT, hmod⟩
                have hrem : ∑ q ∈ P_all.filter (fun q ↦ ((∏ p ∈ S', p) * q) % m = 1 % m) \
                    (P_all \ S').filter (fun q ↦ (∏ p ∈ insert q S', p) % m = 1 % m), w q ≤
                    (k : ℝ) * δ := by
                  calc _ ≤ ∑ q ∈ S', w q := Finset.sum_le_sum_of_subset_of_nonneg heq
                            fun q hq _ ↦ hw_nn q (hS'_sub hq)
                    _ ≤ ∑ _q ∈ S', δ := Finset.sum_le_sum fun q hq ↦ hw_le q (hS'_sub hq)
                    _ = (r : ℝ) * δ := by rw [Finset.sum_const, hS'_card, nsmul_eq_mul]
                    _ ≤ (k : ℝ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hrk.le) hδ_nn
                have hsplit := Finset.sum_sdiff hsub_s (f := w)
                dsimp [err₁]; linarith [hfull, hrem, hsplit]
              calc (W / φm - err₁) * ((1 - ε₀) * (W ^ (k - 1 - r) / ((k - 1 - r).factorial : ℝ)))
                  ≤ (∑ q ∈ (P_all \ S').filter (fun q ↦ (∏ p ∈ insert q S', p) % m = 1 % m), w q) *
                      ((1 - ε₀) * (W ^ (k - 1 - r) / ((k - 1 - r).factorial : ℝ))) :=
                    mul_le_mul_of_nonneg_right hq_sum_ge (mul_nonneg (by linarith) (by positivity))
                _ = ∑ q ∈ (P_all \ S').filter (fun q ↦ (∏ p ∈ insert q S', p) % m = 1 % m),
                      w q * ((1 - ε₀) * (W ^ (k - 1 - r) / ((k - 1 - r).factorial : ℝ))) := by
                    rw [Finset.sum_mul]
                _ ≤ _ := Finset.sum_le_sum fun q hq ↦ by
                    have hqP : q ∈ P_all := Finset.sdiff_subset (Finset.mem_filter.mp hq).1
                    have hmiss : (P_all \ (P_all \ insert q S')).card ≤ k + 2 := by
                      have h1 : P_all \ (P_all \ insert q S') = insert q S' := by
                        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
                        constructor
                        · intro h; by_contra hn; exact h.2 ⟨h.1, hn⟩
                        · intro h
                          have hxP : x ∈ P_all := h.elim (fun e ↦ e ▸ hqP) (fun hs ↦ hS'_sub hs)
                          exact ⟨hxP, fun h2 ↦ h2.2 h⟩
                      rw [h1]
                      have hins : (insert q S').card ≤ r + 1 := (Finset.card_insert_le q S').trans (by omega)
                      omega
                    exact mul_le_mul_of_nonneg_left
                      (hsnd (P_all \ insert q S') Finset.sdiff_subset hmiss (k - 1 - r) (by omega)).1
                      (hw_nn q hqP)
    calc (1 - 2 * ε₀) * ((2 : ℝ) ^ k - 1) / φm - ((2 : ℝ) ^ k - 1) * (err₁ / W)
        ≤ (1 - ε₀) ^ 2 * (W / φm - err₁) * (((2 : ℝ) ^ k - 1) / W) := by
          have h1 : (1 - 2 * ε₀) ≤ (1 - ε₀) ^ 2 := by nlinarith
          have h2 : (1 - ε₀) ^ 2 ≤ 1 := by nlinarith
          have h3 : (1 - 2 * ε₀) * ((2 : ℝ) ^ k - 1) / φm ≤
              (1 - ε₀) ^ 2 * (W / φm) * (((2 : ℝ) ^ k - 1) / W) := by
            have heq : (1 - ε₀) ^ 2 * (W / φm) * (((2 : ℝ) ^ k - 1) / W) =
                (1 - ε₀) ^ 2 * ((2 : ℝ) ^ k - 1) / φm := by field_simp [hW_pos.ne']
            rw [heq]; exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 h2k_sub_pos.le) hφ_pos.le
          have h4 : (1 - ε₀) ^ 2 * err₁ * (((2 : ℝ) ^ k - 1) / W) ≤
              ((2 : ℝ) ^ k - 1) * (err₁ / W) := by
            have heq : err₁ * (((2 : ℝ) ^ k - 1) / W) = ((2 : ℝ) ^ k - 1) * (err₁ / W) := by ring
            rw [← heq]; nlinarith [show 0 ≤ err₁ * (((2 : ℝ) ^ k - 1) / W) by
              have : 0 ≤ err₁ := by dsimp [err₁]; positivity
              positivity]
          linarith
      _ = (∑ r ∈ Finset.range k,
            (1 / ((r + 1 : ℕ) : ℝ)) * ((1 - ε₀) * (W ^ r / (r.factorial : ℝ))) *
              (W / φm - err₁) * ((1 - ε₀) * (W ^ (k - 1 - r) / ((k - 1 - r).factorial : ℝ)))) *
            ((k.factorial : ℝ) / W ^ k) := by
          rw [← hsum_choose, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ ≤ (∑ P ∈ P_all.powersetCard k, (∏ p ∈ P, w p) * f P) * (1 / Zk) :=
          mul_le_mul hlo_raw hinv_Zk_ge (by positivity)
            (Finset.sum_nonneg fun P hP ↦ mul_nonneg
              (Finset.prod_nonneg fun p hp ↦ hw_nn p ((Finset.mem_powersetCard.mp hP).1 hp))
              (Nat.cast_nonneg _))
      _ = E1 := by dsimp [E1]; ring
  -- Second moment upper bound via `triple_congruence_sum_le` + `multinomial_three_cases_le`
  have hE2_le : E2 ≤ E1 + (1 + 2 * ε₀) * ((1 / φm + err / W) ^ 2) * ((2 : ℝ) ^ k - 1) ^ 2 := by
    have hsplit_f2 : ∀ P : Finset ℕ, (f P) ^ 2 = f P +
        (((P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m)) ×ˢ
          (P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m))).filter
          (fun p ↦ p.1 ≠ p.2)).card := fun P ↦ by
      set A := P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m)
      dsimp [f]
      have hsq : A.card * A.card = A.card + ((A ×ˢ A).filter (fun p ↦ p.1 ≠ p.2)).card := by
        have hdiag : ((A ×ˢ A).filter (fun p ↦ p.1 = p.2)).card = A.card := by
          refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
          · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          · intro p₁ h1 p₂ h2 heq
            exact Prod.ext heq (((Finset.mem_filter.mp h1).2.symm.trans heq).trans
              (Finset.mem_filter.mp h2).2)
          · intro S hS; exact ⟨(S, S), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS, hS⟩, rfl⟩, rfl⟩
        have htot := Finset.card_filter_add_card_filter_not (s := A ×ˢ A) (p := fun p ↦ p.1 = p.2)
        rw [Finset.card_product, hdiag] at htot
        simpa [add_comm] using htot.symm
      have hcast : ((A.card * A.card : ℕ) : ℝ) = (A.card : ℝ) +
          (((A ×ˢ A).filter (fun p ↦ p.1 ≠ p.2)).card : ℝ) := by exact_mod_cast hsq
      push_cast at hcast; linarith
    -- For each ordered pair `(S₁, S₂)` with `S₁ ≠ S₂`, group by `(X, Y, Z)` where
    -- either `(A, B, C)` with `B, C` nonempty, `(∅, A, B)` with `A, B` nonempty (`C = ∅`),
    -- or `(∅, A, C)` with `A, C` nonempty (`B = ∅`)!
    set B_ap := W / φm + err
    have hB_nn : 0 ≤ B_ap := by positivity
    have hAP_le : ∀ r : ℕ, r.Coprime m →
        ∑ q ∈ P_all.filter (fun q ↦ q % m = r % m), w q ≤ B_ap := fun r hr ↦ by
      linarith [(abs_le.mp (hAP r hr)).2]
    let goodP (X Y Z : Finset ℕ) : Prop :=
      ((∏ p ∈ X, p) * (∏ p ∈ Y, p)) % m = 1 % m ∧ ((∏ p ∈ X, p) * (∏ p ∈ Z, p)) % m = 1 % m
    let Tsum (x y z : ℕ) : ℝ :=
      ∑ X ∈ P_all.powersetCard x, ∑ Y ∈ (P_all \ X).powersetCard y,
        ∑ Z ∈ (P_all \ (X ∪ Y)).powersetCard z,
          if goodP X Y Z then
            (∏ p ∈ X ∪ Y ∪ Z, w p) * elemSym w (P_all \ (X ∪ Y ∪ Z)) (k - (x + y + z))
          else 0
    have hoff_le := off_diag_pair_sum_le (k := k) hm hP_cop hw_nn hB_nn hAP_le
    have hE2_split : E2 = E1 + (∑ P ∈ P_all.powersetCard k, (∏ p ∈ P, w p) *
          ((((P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m)) ×ˢ
             (P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m))).filter
             (fun p ↦ p.1 ≠ p.2)).card : ℝ)) / Zk := by
      dsimp [E2, E1]; rw [← add_div, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun P _ ↦ by rw [hsplit_f2 P]; ring
    have hmult := multinomial_three_cases_le k
    calc E2
        = E1 + (∑ P ∈ P_all.powersetCard k, (∏ p ∈ P, w p) *
            ((((P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m)) ×ˢ
               (P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m))).filter
               (fun p ↦ p.1 ≠ p.2)).card : ℝ)) / Zk := hE2_split
      _ ≤ E1 + (∑ t ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
              (fun t ↦ 1 ≤ t.1 + t.2.1 ∧ 1 ≤ t.1 + t.2.2 ∧ t.1 + t.2.1 + t.2.2 ≤ k),
              B_ap ^ 2 * W ^ (k - 2) /
                ((t.1.factorial : ℝ) * (t.2.1.factorial : ℝ) * (t.2.2.factorial : ℝ) *
                  ((k - (t.1 + t.2.1 + t.2.2)).factorial : ℝ))) *
              ((1 + 2 * ε₀) * (k.factorial : ℝ) / W ^ k) := by
          refine add_le_add le_rfl ?_
          rw [div_eq_mul_one_div]
          exact mul_le_mul hoff_le hinv_Zk_le (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ by positivity)
      _ = E1 + (1 + 2 * ε₀) * (B_ap / W) ^ 2 *
            (∑ t ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
              (fun t ↦ 1 ≤ t.1 + t.2.1 ∧ 1 ≤ t.1 + t.2.2 ∧ t.1 + t.2.1 + t.2.2 ≤ k),
              (k.factorial : ℝ) / ((t.1.factorial : ℝ) * (t.2.1.factorial : ℝ) *
                (t.2.2.factorial : ℝ) * ((k - (t.1 + t.2.1 + t.2.2)).factorial : ℝ))) := by
          congr 1; rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hsum_le := (Finset.mem_filter.mp ht).2.2.2
          have h1ab := (Finset.mem_filter.mp ht).2.1
          have h1ac := (Finset.mem_filter.mp ht).2.2.1
          have hW2_ne : W ^ (k - 2) ≠ 0 := (pow_pos hW_pos _).ne'
          field_simp [hW_pos.ne', hW2_ne]
          rw [show W ^ k = W ^ 2 * W ^ (k - 2) by rw [← pow_add]; congr 1; omega]; ring
      _ ≤ E1 + (1 + 2 * ε₀) * ((1 / φm + err / W) ^ 2) * ((2 : ℝ) ^ k - 1) ^ 2 := by
          have heq : B_ap / W = 1 / φm + err / W := by dsimp [B_ap]; field_simp [hW_pos.ne']
          rw [heq]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmult (by positivity))
  -- Chebyshev conclusion!
  set M := ((2 : ℝ) ^ k - 1) / φm
  set η₁ := (2 : ℝ) ^ k * err₁ / W
  have hη1_le : η₁ ≤ M / 8 := by
    calc η₁ = (2 : ℝ) ^ k * err₁ / W := rfl
      _ ≤ ((2 : ℝ) ^ k - 1) / (8 * φm) := herr_small
      _ = M / 8 := by dsimp [M]; ring
  obtain ⟨hE1_pos, hdiv_final⟩ := chebyshev_ratio_bound hW_pos hφ_pos h2k_sub_pos
    (by dsimp [err₁]; ring_nf; positivity) herr_nn hε_pos hε_le rfl rfl hη1_le hE1_lo hE2_le
  have hcheb : (∑ P ∈ (P_all.powersetCard k).filter (fun P ↦ f P = 0), ∏ p ∈ P, w p) / Zk ≤
      (E2 - E1 ^ 2) / E1 ^ 2 :=
    chebyshev_zero_prob_le (P_all.powersetCard k) (fun P ↦ ∏ p ∈ P, w p) f
      (fun P hP ↦ Finset.prod_nonneg fun p hp ↦ hw_nn p ((Finset.mem_powersetCard.mp hP).1 hp))
      hZk_pos hE1_pos
  exact hcheb.trans hdiv_final

private lemma mertens_interval_bounds {m z₀ z : ℕ} {α η B_M : ℝ}
    (hm10 : 10 ≤ m) (hα_pos : 0 < α)
    (hMert : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) - B_M| ≤
        2 * (Real.log 4 + 4) / Real.log x)
    (hz0_ge3 : 3 ≤ z₀) (hz0_le_z : z₀ ≤ z) (hmη_ge : 100 ≤ (m : ℝ) ^ η)
    (hz_z0 : 2 * (m : ℝ) ^ η ≤ (m : ℝ) ^ α / (2 * α * Real.log (m : ℝ) + 1))
    (hlog_mp : Real.log (2 * α * Real.log (m : ℝ) + 1) ≤ (η / 2) * Real.log (m : ℝ))
    (hC_half : 4 * (Real.log 4 + 4) / Real.log 2 + 2 * |B_M| + 8 ≤ (η / 2) * Real.log (m : ℝ))
    (hlog_z0_ge : (m : ℝ) ^ η / 2 ≤ Real.log (z₀ : ℝ))
    (hlog_z0_hi : Real.log (z₀ : ℝ) ≤ (m : ℝ) ^ η)
    (hlog_z_lo : (m : ℝ) ^ α / (2 * α * Real.log (m : ℝ) + 1) - Real.log 2 ≤ Real.log (z : ℝ))
    (hlog_z_hi : Real.log (z : ℝ) ≤ (m : ℝ) ^ α / (2 * α * Real.log (m : ℝ) + 1)) :
    (α - 2 * η) * Real.log (m : ℝ) ≤ ∑ p ∈ (Finset.Ioc z₀ z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ∧
    ∑ p ∈ (Finset.Ioc z₀ z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ (α - η / 2) * Real.log (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  let P_all := (Finset.Ioc z₀ z).filter Nat.Prime
  set C_mert : ℝ := 4 * (Real.log 4 + 4) / Real.log 2 + 2 * |B_M| + 8
  have hμ_eq : ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ Nat.primesLE z, (1 : ℝ) / (p : ℝ)) -
      ∑ p ∈ Nat.primesLE z₀, (1 : ℝ) / (p : ℝ) := by
    have hpart : Nat.primesLE z = Nat.primesLE z₀ ∪ P_all := by
      ext p; simp only [Nat.mem_primesLE, Finset.mem_union, P_all, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨hle, hp⟩
        by_cases h : p ≤ z₀
        · exact Or.inl ⟨h, hp⟩
        · exact Or.inr ⟨⟨by omega, hle⟩, hp⟩
      · rintro (⟨h, hp⟩ | ⟨⟨_, hle⟩, hp⟩)
        · exact ⟨h.trans hz0_le_z, hp⟩
        · exact ⟨hle, hp⟩
    have hdisj : Disjoint (Nat.primesLE z₀) P_all := Finset.disjoint_left.mpr fun p h1 h2 ↦
      Nat.not_lt_of_ge (Nat.mem_primesLE.mp h1).1 (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    rw [hpart, Finset.sum_union hdisj]; ring
  have hMz := hMert (z : ℝ) (by exact_mod_cast (by omega : 2 ≤ z))
  have hMz0 := hMert (z₀ : ℝ) (by exact_mod_cast (by omega : 2 ≤ z₀))
  rw [Nat.floor_natCast] at hMz hMz0
  have hll_z_hi : Real.log (Real.log (z : ℝ)) ≤ α * Real.log (m : ℝ) := by
    have hpos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    have hlm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ m))
    have hden : 1 ≤ 2 * α * Real.log (m : ℝ) + 1 := by
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * α) hlm_nn]
    have h1 := Real.log_le_log hpos (hlog_z_hi.trans (div_le_self (by positivity) hden))
    rwa [Real.log_rpow hm_pos] at h1
  have hll_z_lo : α * Real.log (m : ℝ) - Real.log (2 * α * Real.log (m : ℝ) + 1) - Real.log 2 ≤
      Real.log (Real.log (z : ℝ)) := by
    have hl2 : Real.log 2 ≤ (m : ℝ) ^ η := by linarith [Real.log_two_lt_d9, hmη_ge]
    have hdiv_ge : (m : ℝ) ^ α / (2 * α * Real.log (m : ℝ) + 1) / 2 ≤ Real.log (z : ℝ) := by
      linarith [hz_z0, hl2, hlog_z_lo]
    have h1 := Real.log_le_log (by positivity) hdiv_ge
    rw [Real.log_div (by positivity) (by norm_num), Real.log_div (by positivity) (by positivity),
      Real.log_rpow hm_pos] at h1
    exact h1
  have hll_z0_hi : Real.log (Real.log (z₀ : ℝ)) ≤ η * Real.log (m : ℝ) := by
    have := Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))) hlog_z0_hi
    rwa [Real.log_rpow hm_pos] at this
  have hll_z0_lo : η * Real.log (m : ℝ) - Real.log 2 ≤ Real.log (Real.log (z₀ : ℝ)) := by
    have := Real.log_le_log (by positivity) hlog_z0_ge
    rwa [Real.log_div (by positivity) (by norm_num), Real.log_rpow hm_pos] at this
  have herr_z : 2 * (Real.log 4 + 4) / Real.log (z : ℝ) ≤ 2 * (Real.log 4 + 4) / Real.log 2 :=
    div_le_div_of_nonneg_left (by positivity) hlog2_pos
      (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ z)))
  have herr_z0 : 2 * (Real.log 4 + 4) / Real.log (z₀ : ℝ) ≤ 2 * (Real.log 4 + 4) / Real.log 2 :=
    div_le_div_of_nonneg_left (by positivity) hlog2_pos
      (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ z₀)))
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  change (α - 2 * η) * Real.log (m : ℝ) ≤ ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) ∧
    ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) ≤ (α - η / 2) * Real.log (m : ℝ)
  constructor
  · have hzm := (abs_le.mp hMz).1; have hz0m := (abs_le.mp hMz0).2
    have hC_lo : 4 * (Real.log 4 + 4) / Real.log 2 + 2 * Real.log 2 ≤ C_mert := by
      dsimp [C_mert]; linarith [abs_nonneg B_M, hl2]
    rw [hμ_eq]
    have heq4 : 4 * (Real.log 4 + 4) / Real.log 2 =
        2 * (Real.log 4 + 4) / Real.log 2 + 2 * (Real.log 4 + 4) / Real.log 2 := by ring
    linarith [hll_z_lo, hll_z0_hi, hlog_mp, herr_z, herr_z0, hC_half, hC_lo, heq4, hzm, hz0m, hlog2_pos]
  · have hzm := (abs_le.mp hMz).2; have hz0m := (abs_le.mp hMz0).1
    have hC_hi : 4 * (Real.log 4 + 4) / Real.log 2 + Real.log 2 ≤ C_mert := by
      dsimp [C_mert]; linarith [abs_nonneg B_M, hl2]
    rw [hμ_eq]
    have heq4 : 4 * (Real.log 4 + 4) / Real.log 2 =
        2 * (Real.log 4 + 4) / Real.log 2 + 2 * (Real.log 4 + 4) / Real.log 2 := by ring
    linarith [hll_z_hi, hll_z0_lo, herr_z, herr_z0, hC_half, hC_hi, heq4, hzm, hz0m]

private lemma part_ii_B_tendsto {α η δ₀ C_err : ℝ} (hη_pos : 0 < η) (hδ₀_pos : 0 < δ₀) :
    Tendsto (fun m : ℕ ↦
      4 * α / (η ^ 2 * Real.log (m : ℝ)) +
      16 / (m : ℝ) ^ (δ₀ / 2) +
      4000 * (α + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2 * Real.exp (-(m : ℝ) ^ η) +
      100 * (C_err + 1) / (m : ℝ) ^ 2) atTop (𝓝 0) := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hmη := (tendsto_rpow_atTop hη_pos).comp hnat
  have ht1 : Tendsto (fun m : ℕ ↦ 4 * α / (η ^ 2 * Real.log (m : ℝ))) atTop (𝓝 0) := by
    have hc : Tendsto (fun m : ℕ ↦ (4 * α / η ^ 2) * (Real.log (m : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hlog).const_mul (4 * α / η ^ 2)
    exact hc.congr fun m ↦ by ring
  have ht2 : Tendsto (fun m : ℕ ↦ 16 / (m : ℝ) ^ (δ₀ / 2)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Real.rpow_neg] using
      ((tendsto_rpow_neg_atTop (by positivity : 0 < δ₀ / 2)).comp hnat).const_mul 16
  have ht3 : Tendsto (fun m : ℕ ↦
      4000 * (α + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2 * Real.exp (-(m : ℝ) ^ η)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun m : ℕ ↦ Real.exp ((m : ℝ) ^ η) / (m : ℝ) ^ 2) atTop atTop := by
      have ht := (Real.tendsto_exp_div_pow_atTop (⌈2 / η⌉₊ + 1)).comp hmη
      refine tendsto_atTop_mono' atTop ?_ ht
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      dsimp [Function.comp]
      refine div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) ?_
      rw [← Real.rpow_natCast ((m : ℝ) ^ η) _, ← Real.rpow_mul hm_pos.le]
      have : (2 : ℝ) ≤ η * ((⌈2 / η⌉₊ + 1 : ℕ) : ℝ) := by
        have h1 : 2 / η ≤ ((⌈2 / η⌉₊ + 1 : ℕ) : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        have := (div_le_iff₀ hη_pos).mp h1; linarith
      simpa [mul_comm] using Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hm : (1 : ℝ) ≤ m) this
    have hinv := (tendsto_inv_atTop_zero.comp hsub).const_mul (4000 * (α + 1) ^ 2)
    refine squeeze_zero' ?_ ?_ (by simpa using hinv)
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _; positivity
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hlog_le : Real.log (m : ℝ) ≤ (m : ℝ) :=
        (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hm)).trans (by linarith)
      have hsq : (Real.log (m : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hm)) hlog_le 2
      rw [Real.exp_neg]
      have heq : 4000 * (α + 1) ^ 2 * ((m : ℝ) ^ 2 / Real.exp ((m : ℝ) ^ η)) =
          4000 * (α + 1) ^ 2 * (m : ℝ) ^ 2 * (Real.exp ((m : ℝ) ^ η))⁻¹ := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
  have ht4 : Tendsto (fun m : ℕ ↦ 100 * (C_err + 1) / (m : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).comp hnat).const_mul
        (100 * (C_err + 1))
  simpa using (((ht1.add ht2).add ht3).add ht4)


private lemma part_ii_eventually {α η : ℝ} (hα_pos : 0 < α) (hη_pos : 0 < η)
    (hη_le_a : η ≤ α / 8) (C_err : ℝ) :
    (∀ᶠ m : ℕ in atTop, 2 * (m : ℝ) ≤ Real.exp ((m : ℝ) ^ η)) ∧
    (∀ᶠ m : ℕ in atTop, 20 / Real.sqrt (Real.exp ((m : ℝ) ^ η) / 2) ≤ 1 / (m : ℝ) ^ (4 * α + 6)) ∧
    (∀ᶠ m : ℕ in atTop, 2 * (m : ℝ) ^ η ≤ (m : ℝ) ^ α / (2 * α * Real.log (m : ℝ) + 1)) ∧
    (∀ᶠ m : ℕ in atTop, Real.log (2 * α * Real.log (m : ℝ) + 1) ≤ (η / 2) * Real.log (m : ℝ)) ∧
    (∀ᶠ m : ℕ in atTop, 16 * (C_err + 1) ≤ (m : ℝ) ^ (2 : ℝ)) ∧
    (∀ᶠ m : ℕ in atTop, 8 * α * Real.log (m : ℝ) * Real.exp (-(m : ℝ) ^ η) ≤ 1 / (m : ℝ) ^ (4 * α + 6)) ∧
    (∀ᶠ m : ℕ in atTop, 100 * (α + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2 * Real.exp (-(m : ℝ) ^ η) ≤ 1 / 8) := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hmη := (tendsto_rpow_atTop hη_pos).comp hnat
  have hev_z0_gt_m : ∀ᶠ m : ℕ in atTop,
      2 * (m : ℝ) ≤ Real.exp ((m : ℝ) ^ η) := by
    have ht := (Real.tendsto_exp_div_pow_atTop (⌈1 / η⌉₊ + 1)).comp hmη
    filter_upwards [ht.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℕ)] with m hge hm1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    dsimp [Function.comp] at hge
    have hmp : (m : ℝ) ≤ ((m : ℝ) ^ η) ^ (⌈1 / η⌉₊ + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
      have : (1 : ℝ) ≤ η * ((⌈1 / η⌉₊ + 1 : ℕ) : ℝ) := by
        have h1 : 1 / η ≤ ((⌈1 / η⌉₊ + 1 : ℕ) : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        have := (div_le_iff₀ hη_pos).mp h1; linarith
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1 : (1 : ℝ) ≤ m) this
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < ((m : ℝ) ^ η) ^ (⌈1 / η⌉₊ + 1))).mp hge
    linarith
  have hev_sqrt_z0 : ∀ᶠ m : ℕ in atTop,
      20 / Real.sqrt (Real.exp ((m : ℝ) ^ η) / 2) ≤ 1 / (m : ℝ) ^ (4 * α + 6) := by
    let P_exp : ℕ := ⌈2 * (4 * α + 6) / η⌉₊ + 1
    have ht := (Real.tendsto_exp_div_pow_atTop P_exp).comp (hmη.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [ht.eventually_ge_atTop (80 * (2 : ℝ) ^ P_exp), eventually_ge_atTop (1 : ℕ)] with m hge hm1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    dsimp [Function.comp] at hge
    have hsq : Real.sqrt (Real.exp ((m : ℝ) ^ η) / 2) = Real.exp ((1 / 2) * (m : ℝ) ^ η) / Real.sqrt 2 := by
      rw [Real.sqrt_div (Real.exp_pos _).le, Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
    have hmp : (m : ℝ) ^ (4 * α + 6) ≤ ((m : ℝ) ^ η) ^ P_exp := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
      have : 4 * α + 6 ≤ η * (P_exp : ℝ) := by
        have h1 : 2 * (4 * α + 6) / η ≤ (P_exp : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        have := (div_le_iff₀ hη_pos).mp h1; linarith
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1 : (1 : ℝ) ≤ m) this
    have hmul : ((1 / 2) * (m : ℝ) ^ η) ^ P_exp = ((m : ℝ) ^ η) ^ P_exp / (2 : ℝ) ^ P_exp := by
      rw [mul_pow, one_div_pow, one_div, inv_mul_eq_div]
    rw [hmul, div_div_eq_mul_div, le_div_iff₀ (by positivity)] at hge
    have h2p_ne : (2 : ℝ) ^ P_exp ≠ 0 := by positivity
    have hge' : 80 * ((m : ℝ) ^ η) ^ P_exp ≤ Real.exp ((1 / 2) * (m : ℝ) ^ η) := by
      have := mul_le_mul_of_nonneg_right hge (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ P_exp))
      field_simp [h2p_ne] at this ⊢; linarith
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith [Real.sqrt_nonneg 2]
    rw [hsq, div_div_eq_mul_div, div_le_div_iff₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hm_pos _)]
    calc 20 * Real.sqrt 2 * (m : ℝ) ^ (4 * α + 6)
        ≤ 20 * 2 * (m : ℝ) ^ (4 * α + 6) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq2 (by norm_num)) (by positivity)
      _ ≤ 80 * ((m : ℝ) ^ η) ^ P_exp := by nlinarith [hmp, Real.rpow_pos_of_pos hm_pos (4 * α + 6)]
      _ ≤ Real.exp ((1 / 2) * (m : ℝ) ^ η) := hge'
      _ = 1 * Real.exp ((1 / 2) * (m : ℝ) ^ η) := (one_mul _).symm
  have hev_z_gt_z0 : ∀ᶠ m : ℕ in atTop,
      2 * (m : ℝ) ^ η ≤ (m : ℝ) ^ α / (2 * α * Real.log (m : ℝ) + 1) := by
    have hlim : Tendsto (fun m : ℕ ↦ (2 * α * Real.log (m : ℝ) + 1) / (m : ℝ) ^ (α - η))
        atTop (𝓝 0) := by
      have hc_pos : 0 < α - η := by linarith
      have hlin : Tendsto (fun t : ℝ ↦ t / Real.exp ((α - η) * t)) atTop (𝓝 0) := by
        have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop hc_pos)
        have hmul0 : Tendsto (fun t : ℝ ↦ (1 / (α - η)) * (((α - η) * t) ^ 1 * Real.exp (-((α - η) * t))))
            atTop (𝓝 0) := by simpa using this.const_mul (1 / (α - η))
        exact hmul0.congr fun t ↦ by rw [pow_one, Real.exp_neg]; field_simp [hc_pos.ne']
      have h1 : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ) ^ (α - η)) atTop (𝓝 0) :=
        (hlin.comp hlog).congr' (by
          filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
          dsimp [Function.comp]
          rw [mul_comm (α - η), ← Real.rpow_def_of_pos (Nat.cast_pos.mpr hm)])
      have h2 : Tendsto (fun m : ℕ ↦ 1 / (m : ℝ) ^ (α - η)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop hc_pos).comp hnat).congr fun m ↦ by
          dsimp [Function.comp]; rw [Real.rpow_neg (Nat.cast_nonneg m), one_div]
      have hsum0 : Tendsto (fun m : ℕ ↦ 2 * α * (Real.log (m : ℝ) / (m : ℝ) ^ (α - η)) + 1 / (m : ℝ) ^ (α - η))
          atTop (𝓝 0) := by simpa using (h1.const_mul (2 * α)).add h2
      exact hsum0.congr fun m ↦ by ring
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop (1 : ℕ)] with m hlt hm1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have h1 := ((div_lt_iff₀ (Real.rpow_pos_of_pos hm_pos _)).mp hlt).le
    rw [le_div_iff₀ (by positivity)]
    have hadd : (m : ℝ) ^ η * (m : ℝ) ^ (α - η) = (m : ℝ) ^ α := by
      rw [← Real.rpow_add hm_pos]; ring_nf
    nlinarith [h1, hadd, Real.rpow_pos_of_pos hm_pos η]
  have hev_log_m_pow : ∀ᶠ m : ℕ in atTop,
      Real.log (2 * α * Real.log (m : ℝ) + 1) ≤ (η / 2) * Real.log (m : ℝ) := by
    have hlim : Tendsto (fun m : ℕ ↦ Real.log (2 * α * Real.log (m : ℝ) + 1) / Real.log (m : ℝ))
        atTop (𝓝 0) := by
      have ha : Tendsto (fun x : ℝ ↦ Real.log (2 * α * x + 1) / x) atTop (𝓝 0) := by
        have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
        have hcomp := h.comp ((tendsto_id.const_mul_atTop (by positivity : 0 < 2 * α)).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))
        have hsub : Tendsto (fun x : ℝ ↦ (2 * α * x + 1) / x) atTop (𝓝 (2 * α)) := by
          have hadd : Tendsto (fun x : ℝ ↦ 2 * α + 1 / x) atTop (𝓝 (2 * α + 0)) := by
            refine (tendsto_const_nhds (x := 2 * α)).add ?_
            have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
            exact hinv.congr fun x ↦ (one_div x).symm
          have hadd' : Tendsto (fun x : ℝ ↦ 2 * α + 1 / x) atTop (𝓝 (2 * α)) := by
            rwa [add_zero] at hadd
          refine hadd'.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          field_simp [hx.ne']
        have hmul0 : Tendsto (fun x : ℝ ↦
            (Real.log (2 * α * x + 1) ^ (1 : ℝ) / (1 * (2 * α * x + 1) + 0)) *
              ((2 * α * x + 1) / x)) atTop (𝓝 0) := by
          simpa using hcomp.mul hsub
        refine hmul0.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hne : 2 * α * x + 1 ≠ 0 := by positivity
        rw [Real.rpow_one, one_mul, add_zero]
        field_simp [hx.ne', hne]
      exact ha.comp hlog
    filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < η / 2)),
      eventually_ge_atTop (3 : ℕ)] with m hlt hm3
    have hlm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    exact ((div_lt_iff₀ hlm_pos).mp hlt).le
  have hev_err_small : ∀ᶠ m : ℕ in atTop,
      16 * (C_err + 1) ≤ (m : ℝ) ^ (2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (⌈16 * (C_err + 1)⌉₊ + 1)] with m hm
    have h1 : 16 * (C_err + 1) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈16 * (C_err + 1)⌉₊ ≤ m))
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ (2 : ℝ) := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      simpa using Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hev_exp_k1 : ∀ᶠ m : ℕ in atTop,
      8 * α * Real.log (m : ℝ) * Real.exp (-(m : ℝ) ^ η) ≤ 1 / (m : ℝ) ^ (4 * α + 6) := by
    let Q_exp : ℕ := ⌈(4 * α + 8) / η⌉₊ + 1
    have ht := (Real.tendsto_exp_div_pow_atTop Q_exp).comp hmη
    filter_upwards [ht.eventually_ge_atTop (8 * α), eventually_ge_atTop (1 : ℕ)] with m hge hm1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    dsimp [Function.comp] at hge
    have hmp : (m : ℝ) ^ (4 * α + 8) ≤ ((m : ℝ) ^ η) ^ Q_exp := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
      have : 4 * α + 8 ≤ η * (Q_exp : ℝ) := by
        have h1 : (4 * α + 8) / η ≤ (Q_exp : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        have := (div_le_iff₀ hη_pos).mp h1; linarith
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1 : (1 : ℝ) ≤ m) this
    have hlog_le : Real.log (m : ℝ) ≤ (m : ℝ) :=
      (Real.log_le_sub_one_of_pos hm_pos).trans (by linarith)
    have hge' : 8 * α * (m : ℝ) ^ (4 * α + 8) ≤ Real.exp ((m : ℝ) ^ η) := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < ((m : ℝ) ^ η) ^ Q_exp)).mp hge
      nlinarith
    rw [Real.exp_neg, show 8 * α * Real.log (m : ℝ) * (Real.exp ((m : ℝ) ^ η))⁻¹ =
      (8 * α * Real.log (m : ℝ)) / Real.exp ((m : ℝ) ^ η) by ring,
      div_le_div_iff₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hm_pos _)]
    have hadd : (m : ℝ) * (m : ℝ) ^ (4 * α + 6) ≤ (m : ℝ) ^ (4 * α + 8) := by
      calc (m : ℝ) * (m : ℝ) ^ (4 * α + 6)
          = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (4 * α + 6) := by rw [Real.rpow_one]
        _ = (m : ℝ) ^ (1 + (4 * α + 6)) := (Real.rpow_add hm_pos 1 (4 * α + 6)).symm
        _ ≤ (m : ℝ) ^ (4 * α + 8) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1 : (1 : ℝ) ≤ m) (by linarith)
    calc 8 * α * Real.log (m : ℝ) * (m : ℝ) ^ (4 * α + 6)
        ≤ 8 * α * (m : ℝ) * (m : ℝ) ^ (4 * α + 6) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity)) (by positivity)
      _ = 8 * α * ((m : ℝ) * (m : ℝ) ^ (4 * α + 6)) := by ring
      _ ≤ 8 * α * (m : ℝ) ^ (4 * α + 8) := mul_le_mul_of_nonneg_left hadd (by positivity)
      _ ≤ Real.exp ((m : ℝ) ^ η) := hge'
      _ = 1 * Real.exp ((m : ℝ) ^ η) := (one_mul _).symm
  have hev_eps_small : ∀ᶠ m : ℕ in atTop,
      100 * (α + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2 * Real.exp (-(m : ℝ) ^ η) ≤ 1 / 8 := by
    have hsub : Tendsto (fun m : ℕ ↦ 100 * (α + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2 * Real.exp (-(m : ℝ) ^ η))
        atTop (𝓝 0) := by
      have ht := (Real.tendsto_exp_div_pow_atTop (⌈2 / η⌉₊ + 1)).comp hmη
      have hsub2 : Tendsto (fun m : ℕ ↦ Real.exp ((m : ℝ) ^ η) / (m : ℝ) ^ 2) atTop atTop :=
        tendsto_atTop_mono' atTop (by
          filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          dsimp [Function.comp]
          refine div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) ?_
          rw [← Real.rpow_natCast ((m : ℝ) ^ η) _, ← Real.rpow_mul hm_pos.le]
          have : (2 : ℝ) ≤ η * ((⌈2 / η⌉₊ + 1 : ℕ) : ℝ) := by
            have h1 : 2 / η ≤ ((⌈2 / η⌉₊ + 1 : ℕ) : ℝ) :=
              (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
            have := (div_le_iff₀ hη_pos).mp h1; linarith
          simpa [mul_comm] using Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast hm : (1 : ℝ) ≤ m) this) ht
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
        (by simpa using (tendsto_inv_atTop_zero.comp hsub2).const_mul (100 * (α + 1) ^ 2))
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hlog_le : Real.log (m : ℝ) ≤ (m : ℝ) :=
        (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hm)).trans (by linarith)
      have hsq : (Real.log (m : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hm)) hlog_le 2
      rw [Real.exp_neg]
      rw [show 100 * (α + 1) ^ 2 * ((m : ℝ) ^ 2 / Real.exp ((m : ℝ) ^ η)) =
        100 * (α + 1) ^ 2 * (m : ℝ) ^ 2 * (Real.exp ((m : ℝ) ^ η))⁻¹ by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
    filter_upwards [hsub.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with m hlt
    exact hlt.le

  exact ⟨hev_z0_gt_m, hev_sqrt_z0, hev_z_gt_z0, hev_log_m_pow, hev_err_small, hev_exp_k1, hev_eps_small⟩

private lemma part_ii_AP_all {m z₀ z A_exp : ℕ} {α η C_sw C_err err_sw : ℝ}
    {P_all : Finset ℕ} {w : ℕ → ℝ} {W : ℝ}
    (hm10 : 10 ≤ m) (hα_pos : 0 < α) (hη_pos : 0 < η) (hηA : 4 * α + 6 ≤ η * (A_exp : ℝ))
    (hA_pos : (0 : ℝ) < (A_exp : ℝ)) (hC_sw_pos : 0 < C_sw)
    (hC_err_eq : C_err = 2 * (C_sw * (2 : ℝ) ^ A_exp + 1))
    (herr_sw_eq : err_sw = C_err / (m : ℝ) ^ (4 * α + 6))
    (hmη_ge : 100 ≤ (m : ℝ) ^ η)
    (hmη_big : max 100 (max (2 * Real.log 2 + 4) (2 ^ (A_exp + 2) + 4)) ≤ (m : ℝ) ^ η)
    (hz0_ge3 : 3 ≤ z₀) (hz0_le_z : z₀ ≤ z)
    (hz0_ge_half : Real.exp ((m : ℝ) ^ η) / 2 ≤ (z₀ : ℝ))
    (hlog_z0_ge : (m : ℝ) ^ η / 2 ≤ Real.log (z₀ : ℝ))
    (hsq_z0 : 20 / Real.sqrt (Real.exp ((m : ℝ) ^ η) / 2) ≤ 1 / (m : ℝ) ^ (4 * α + 6))
    (hP_all_eq : P_all = (Finset.Ioc z₀ z).filter Nat.Prime)
    (hP_all : ∀ p ∈ P_all, p.Prime ∧ m < p)
    (hw_eq : w = fun p : ℕ ↦ (1 : ℝ) / ((p : ℝ) - 1))
    (hW_eq : W = ∑ p ∈ P_all, w p)
    (hSW : ∀ a b m r : ℕ, 3 ≤ a → a ≤ b → 1 ≤ m → (m : ℝ) ≤ (Real.log (a : ℝ)) ^ ((A_exp : ℝ) + 2) →
      r.Coprime m →
      |(∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m), (1 : ℝ) / ((p : ℝ) - 1)) -
        (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) / (m.totient : ℝ)| ≤
        C_sw / (Real.log (a : ℝ)) ^ (A_exp : ℝ) + 20 / Real.sqrt (a : ℝ)) :
    ∀ r : ℕ, r.Coprime m →
      |(∑ q ∈ P_all.filter (fun q ↦ q % m = r % m), w q) - W / (m.totient : ℝ)| ≤ err_sw := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  subst hW_eq; subst hw_eq; subst hP_all_eq; subst herr_sw_eq; subst hC_err_eq
  set P_all := (Finset.Ioc z₀ z).filter Nat.Prime
  set w : ℕ → ℝ := fun p ↦ 1 / ((p : ℝ) - 1)
  set W := ∑ p ∈ P_all, w p
  set err_sw := 2 * (C_sw * (2 : ℝ) ^ A_exp + 1) / (m : ℝ) ^ (4 * α + 6)
  have hsingle : ∀ r : ℕ, r.Coprime m →
      |(∑ q ∈ P_all.filter (fun q ↦ q % m = r % m), w q) -
        (Real.log (Real.log (z : ℝ)) - Real.log (Real.log (z₀ : ℝ))) / (m.totient : ℝ)| ≤
        err_sw / 2 := by
    intro r hr
    have hm_le_pow : (m : ℝ) ≤ (Real.log (z₀ : ℝ)) ^ ((A_exp : ℝ) + 2) := by
      have h1 : (m : ℝ) ^ η / 2 ≤ Real.log (z₀ : ℝ) := hlog_z0_ge
      have hpow := pow_le_pow_left₀ (by positivity) h1 (A_exp + 2)
      have h2 : (2 : ℝ) ^ (A_exp + 2) ≤ (m : ℝ) ^ η := by
        have := (le_max_right _ _).trans ((le_max_right _ _).trans hmη_big); linarith
      have hge : (m : ℝ) ≤ ((m : ℝ) ^ η / 2) ^ (A_exp + 2) := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        have hpow1 : (m : ℝ) ^ η * (m : ℝ) ≤ ((m : ℝ) ^ η) ^ (A_exp + 2) := by
          rw [show ((m : ℝ) ^ η) ^ (A_exp + 2) = (m : ℝ) ^ η * ((m : ℝ) ^ η) ^ (A_exp + 1) by
            rw [pow_succ']]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.rpow_natCast ((m : ℝ) ^ η) _, ← Real.rpow_mul hm_pos.le]
          have : (1 : ℝ) ≤ η * ((A_exp + 1 : ℕ) : ℝ) := by
            push_cast; linarith [hηA, hα_pos, hη_pos]
          simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) this
        nlinarith [h2, hpow1]
      have hcast : ((Real.log (z₀ : ℝ)) ^ (A_exp + 2) : ℝ) = (Real.log (z₀ : ℝ)) ^ ((A_exp : ℝ) + 2) := by
        norm_cast
      linarith [hpow, hge, hcast]
    have hsw := hSW z₀ z m r hz0_ge3 hz0_le_z (by omega) hm_le_pow hr
    have h1 : C_sw / (Real.log (z₀ : ℝ)) ^ (A_exp : ℝ) ≤
        (C_sw * 2 ^ A_exp) / (m : ℝ) ^ (4 * α + 6) := by
      have hpow := Real.rpow_le_rpow (by positivity) hlog_z0_ge hA_pos.le
      rw [Real.div_rpow (by positivity) (by norm_num)] at hpow
      have hpow2 : (m : ℝ) ^ (4 * α + 6) ≤ ((m : ℝ) ^ η) ^ (A_exp : ℝ) := by
        rw [← Real.rpow_mul hm_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) hηA
      have hden : (m : ℝ) ^ (4 * α + 6) / (2 : ℝ) ^ (A_exp : ℝ) ≤ (Real.log (z₀ : ℝ)) ^ (A_exp : ℝ) :=
        (div_le_div_of_nonneg_right hpow2 (by positivity)).trans hpow
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith [hlog_z0_ge, hmη_ge]) _) (by positivity)]
      have : (2 : ℝ) ^ (A_exp : ℝ) = (2 : ℝ) ^ A_exp := Real.rpow_natCast 2 A_exp
      rw [this] at hden
      have hden' : (m : ℝ) ^ (4 * α + 6) ≤ (2 : ℝ) ^ A_exp * (Real.log (z₀ : ℝ)) ^ (A_exp : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ A_exp)
        have hne : (2 : ℝ) ^ A_exp ≠ 0 := by positivity
        field_simp [hne] at h; linarith
      calc C_sw * (m : ℝ) ^ (4 * α + 6)
          ≤ C_sw * ((2 : ℝ) ^ A_exp * (Real.log (z₀ : ℝ)) ^ (A_exp : ℝ)) :=
            mul_le_mul_of_nonneg_left hden' hC_sw_pos.le
        _ = C_sw * (2 : ℝ) ^ A_exp * (Real.log (z₀ : ℝ)) ^ (A_exp : ℝ) := by ring
    have h2 : 20 / Real.sqrt (z₀ : ℝ) ≤ 1 / (m : ℝ) ^ (4 * α + 6) :=
      (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt hz0_ge_half)).trans hsq_z0
    have heq_e : (C_sw * (2 : ℝ) ^ A_exp) / (m : ℝ) ^ (4 * α + 6) +
        1 / (m : ℝ) ^ (4 * α + 6) = err_sw / 2 := by
      dsimp [err_sw]; ring
    have hsum_eq : ∑ q ∈ P_all.filter (fun q ↦ q % m = r % m), w q =
        ∑ p ∈ (Finset.Ioc z₀ z).filter (fun p ↦ p.Prime ∧ p % m = r % m), (1 : ℝ) / ((p : ℝ) - 1) := by
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext p; simp only [P_all, Finset.mem_filter, and_assoc]
    rw [hsum_eq]
    exact hsw.trans (by linarith [h1, h2, heq_e])
  -- Compare `W` to `log log z - log log z₀` by summing `hsingle` over `r ∈ (ZMod m)ˣ`!
  have hW_eq : W = ∑ r ∈ (Finset.range m).filter (fun r ↦ r.Coprime m),
      ∑ q ∈ P_all.filter (fun q ↦ q % m = r % m), w q := by
    rw [← Finset.sum_biUnion (fun r₁ h1 r₂ h2 hne ↦ Finset.disjoint_left.mpr fun q hq1 hq2 ↦ by
      have m1 := (Finset.mem_filter.mp hq1).2
      have m2 := (Finset.mem_filter.mp hq2).2
      have l1 := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have l2 := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
      rw [Nat.mod_eq_of_lt l1] at m1; rw [Nat.mod_eq_of_lt l2] at m2
      exact hne (m1.symm.trans m2))]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext q; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hq
      have hcop := (hP_all q hq).1.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (hP_all q hq).2)
      refine ⟨q % m, ⟨Nat.mod_lt q (by omega), by
        rw [Nat.Coprime, ← Nat.gcd_rec m q, Nat.gcd_comm]
        exact hcop⟩, hq, ?_⟩
      rw [Nat.mod_mod]
    · rintro ⟨_, _, hq, _⟩; exact hq
  intro r hr
  set main := (Real.log (Real.log (z : ℝ)) - Real.log (Real.log (z₀ : ℝ))) / (m.totient : ℝ)
  have hcard_cop : ((Finset.range m).filter (fun r ↦ r.Coprime m)).card = m.totient := by
    rw [Nat.totient_eq_card_coprime]; congr 1; ext x; simp [Nat.coprime_comm]
  have hW_diff : |W / (m.totient : ℝ) - main| ≤ err_sw / 2 := by
    have htot_pos : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have heq : W - (m.totient : ℝ) * main =
        ∑ r' ∈ (Finset.range m).filter (fun r ↦ r.Coprime m),
          ((∑ q ∈ P_all.filter (fun q ↦ q % m = r' % m), w q) - main) := by
      rw [Finset.sum_sub_distrib, ← hW_eq, Finset.sum_const, hcard_cop, nsmul_eq_mul]
    rw [show W / (m.totient : ℝ) - main = (W - (m.totient : ℝ) * main) / (m.totient : ℝ) by
      field_simp [htot_pos.ne'], abs_div, abs_of_pos htot_pos, div_le_iff₀ htot_pos, heq]
    calc _ ≤ ∑ r' ∈ (Finset.range m).filter (fun r ↦ r.Coprime m),
            |(∑ q ∈ P_all.filter (fun q ↦ q % m = r' % m), w q) - main| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r' ∈ (Finset.range m).filter (fun r ↦ r.Coprime m), err_sw / 2 :=
            Finset.sum_le_sum fun r' hr' ↦ hsingle r' (Finset.mem_filter.mp hr').2
      _ = err_sw / 2 * (m.totient : ℝ) := by rw [Finset.sum_const, hcard_cop, nsmul_eq_mul, mul_comm]
  have htri := abs_sub_le (∑ q ∈ P_all.filter (fun q ↦ q % m = r % m), w q) main (W / (m.totient : ℝ))
  rw [abs_sub_comm main (W / (m.totient : ℝ))] at htri
  linarith [htri, hsingle r hr, hW_diff]


private lemma slice_eta_small {m k : ℕ} {α C_err err_sw δ_w W : ℝ}
    (hm10 : 10 ≤ m) (hα_pos : 0 < α) (hC_err_pos : 0 < C_err)
    (hW_ge1 : 1 ≤ W)
    (h2k_sub_ge : (1 / 2) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k - 1)
    (herr_sw_eq : err_sw = C_err / (m : ℝ) ^ (4 * α + 6))
    (hkδ_le : (k : ℝ) * δ_w ≤ 1 / (m : ℝ) ^ (4 * α + 6))
    (hδw_nn : 0 ≤ δ_w) :
    (m : ℝ) * ((2 : ℝ) ^ k * (err_sw + (k : ℝ) * δ_w) / W) / ((2 : ℝ) ^ k - 1) ≤
      (C_err + 1) / (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h2k_s_pos : 0 < (2 : ℝ) ^ k - 1 := by
    have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    linarith [h2k_sub_ge, this]
  have hnum : (2 : ℝ) ^ k * (err_sw + (k : ℝ) * δ_w) / W ≤
      (2 : ℝ) ^ k * ((C_err + 1) / (m : ℝ) ^ (4 * α + 6)) := by
    have h1 : err_sw + (k : ℝ) * δ_w ≤ (C_err + 1) / (m : ℝ) ^ (4 * α + 6) := by
      rw [herr_sw_eq, add_div]; linarith [hkδ_le]
    have hnn : 0 ≤ err_sw + (k : ℝ) * δ_w := by rw [herr_sw_eq]; positivity
    exact (div_le_self (mul_nonneg (by positivity) hnn) hW_ge1).trans
      (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hratio : (2 : ℝ) ^ k / ((2 : ℝ) ^ k - 1) ≤ 2 := by
    rw [div_le_iff₀ h2k_s_pos]; linarith [h2k_sub_ge]
  calc (m : ℝ) * ((2 : ℝ) ^ k * (err_sw + (k : ℝ) * δ_w) / W) / ((2 : ℝ) ^ k - 1)
      ≤ (m : ℝ) * ((2 : ℝ) ^ k * ((C_err + 1) / (m : ℝ) ^ (4 * α + 6))) / ((2 : ℝ) ^ k - 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hm_pos.le) h2k_s_pos.le
    _ = ((2 : ℝ) ^ k / ((2 : ℝ) ^ k - 1)) * ((C_err + 1) / (m : ℝ) ^ (4 * α + 5)) := by
        have hpow : (m : ℝ) ^ (4 * α + 6) = (m : ℝ) * (m : ℝ) ^ (4 * α + 5) := by
          rw [show (m : ℝ) * (m : ℝ) ^ (4 * α + 5) = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (4 * α + 5) by
            rw [Real.rpow_one], ← Real.rpow_add hm_pos]; ring_nf
        rw [hpow]; field_simp [hm_pos.ne', (Real.rpow_pos_of_pos hm_pos (4 * α + 5)).ne']
    _ ≤ 2 * ((C_err + 1) / (m : ℝ) ^ (4 * α + 5)) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
    _ ≤ (C_err + 1) / (m : ℝ) ^ 2 := by
        rw [show 2 * ((C_err + 1) / (m : ℝ) ^ (4 * α + 5)) =
          (2 * (C_err + 1)) / (m : ℝ) ^ (4 * α + 5) by ring,
          div_le_div_iff₀ (Real.rpow_pos_of_pos hm_pos _) (by positivity)]
        have hmp : 2 * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ (4 * α + 5) := by
          have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
          have hadd : (m : ℝ) * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ (4 * α + 5) := by
            have h1 : (m : ℝ) ^ 2 = (m : ℝ) ^ (2 : ℝ) := by norm_cast
            rw [h1, show (m : ℝ) * (m : ℝ) ^ (2 : ℝ) = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (2 : ℝ) by
              rw [Real.rpow_one], ← Real.rpow_add hm_pos]
            exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1 ≤ m)) (by linarith)
          exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans hadd
        calc 2 * (C_err + 1) * (m : ℝ) ^ 2
            = (C_err + 1) * (2 * (m : ℝ) ^ 2) := by ring
          _ ≤ (C_err + 1) * (m : ℝ) ^ (4 * α + 5) := mul_le_mul_of_nonneg_left hmp (by linarith)

open Classical in
private lemma slice_tail_to_primeProb {m k : ℕ} {P_all : Finset ℕ} {w : ℕ → ℝ} {f : Finset ℕ → ℝ}
    {δ₀ C_err err_sw δ_w ε₀ B_sl W : ℝ}
    (hm10 : 10 ≤ m) (hC_err_pos : 0 < C_err) (hW_pos : 0 < W)
    (herr_s : 16 * (C_err + 1) ≤ (m : ℝ) ^ (2 : ℝ))
    (hε_s : ε₀ ≤ 1 / 8)
    (hBsl_eq : B_sl = 16 / (m : ℝ) ^ (δ₀ / 2) + 40 * ε₀ + 100 * (C_err + 1) / (m : ℝ) ^ 2)
    (hP_all : ∀ p ∈ P_all, p.Prime ∧ m < p)
    (hw_eq : w = fun p : ℕ ↦ (1 : ℝ) / ((p : ℝ) - 1))
    (hW_eq : W = ∑ p ∈ P_all, w p)
    (hW_ge1 : 1 ≤ W) (hδw_nn : 0 ≤ δ_w) (herr_sw_nn : 0 ≤ err_sw)
    (hw_le_d : ∀ p ∈ P_all, w p ≤ δ_w)
    (hε1 : (∑ p ∈ P_all, (w p) ^ 2) / 2 * (k : ℝ) ^ 2 / W ^ 2 ≤ ε₀ / 2)
    (hε2 : (k : ℝ) * ((k : ℝ) + 2) * δ_w / W ≤ ε₀ / 2)
    (hφ_le_m : (m.totient : ℝ) ≤ (m : ℝ))
    (h2k_lo : (m : ℝ) ^ (1 + δ₀ / 2) ≤ (2 : ℝ) ^ k)
    (h2k_sub_ge : (1 / 2) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k - 1)
    (hη_slice : (m.totient : ℝ) * ((2 : ℝ) ^ k * (err_sw + (k : ℝ) * δ_w) / W) /
      ((2 : ℝ) ^ k - 1) ≤ (C_err + 1) / (m : ℝ) ^ 2)
    (hsl : (∑ P ∈ (P_all.powersetCard k).filter (fun P ↦ f P = 0), ∏ p ∈ P, w p) /
      elemSym w P_all k ≤
      4 * (m.totient : ℝ) / ((2 : ℝ) ^ k - 1) + 40 * ε₀ +
        24 * (m.totient : ℝ) * ((2 : ℝ) ^ k * (err_sw + (k : ℝ) * δ_w) / W) / ((2 : ℝ) ^ k - 1) +
        8 * (m.totient : ℝ) ^ 2 * ((2 : ℝ) ^ k * (err_sw + (k : ℝ) * δ_w) / W) ^ 2 /
          ((2 : ℝ) ^ k - 1) ^ 2) :
    ∑ P ∈ (P_all.powersetCard k).filter (fun P ↦ f P = 0), primeProb P_all P ≤
      B_sl * ∑ P ∈ P_all.powersetCard k, primeProb P_all P := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h2k_s_pos : 0 < (2 : ℝ) ^ k - 1 := by
    linarith [h2k_sub_ge, h2k_lo, Real.rpow_pos_of_pos hm_pos (1 + δ₀ / 2)]
  have hterm1 : 4 * (m.totient : ℝ) / ((2 : ℝ) ^ k - 1) ≤ 16 / (m : ℝ) ^ (δ₀ / 2) := by
    rw [div_le_div_iff₀ h2k_s_pos (Real.rpow_pos_of_pos hm_pos _)]
    have hadd : (m : ℝ) * (m : ℝ) ^ (δ₀ / 2) = (m : ℝ) ^ (1 + δ₀ / 2) := by
      rw [show (m : ℝ) * (m : ℝ) ^ (δ₀ / 2) = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (δ₀ / 2) by
        rw [Real.rpow_one], ← Real.rpow_add hm_pos]
    calc 4 * (m.totient : ℝ) * (m : ℝ) ^ (δ₀ / 2)
        ≤ 4 * (m : ℝ) * (m : ℝ) ^ (δ₀ / 2) :=
          mul_le_mul_of_nonneg_right (by linarith [hφ_le_m]) (by positivity)
      _ = 4 * ((m : ℝ) * (m : ℝ) ^ (δ₀ / 2)) := by ring
      _ = 4 * (m : ℝ) ^ (1 + δ₀ / 2) := by rw [hadd]
      _ ≤ 4 * (2 : ℝ) ^ k := by linarith [h2k_lo]
      _ ≤ 8 * ((2 : ℝ) ^ k - 1) := by linarith [h2k_sub_ge]
      _ ≤ 16 * ((2 : ℝ) ^ k - 1) := by linarith [h2k_s_pos]
  have hterm3 : 24 * (m.totient : ℝ) * ((2 : ℝ) ^ k * (err_sw + (k : ℝ) * δ_w) / W) /
      ((2 : ℝ) ^ k - 1) ≤ 24 * (C_err + 1) / (m : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hη_slice (by norm_num : (0 : ℝ) ≤ 24)
    have hL : 24 * ((m.totient : ℝ) * ((2 : ℝ) ^ k * (err_sw + (k : ℝ) * δ_w) / W) / ((2 : ℝ) ^ k - 1)) =
        24 * (m.totient : ℝ) * ((2 : ℝ) ^ k * (err_sw + (k : ℝ) * δ_w) / W) / ((2 : ℝ) ^ k - 1) := by ring
    have hR : 24 * ((C_err + 1) / (m : ℝ) ^ 2) = 24 * (C_err + 1) / (m : ℝ) ^ 2 := by ring
    linarith [this, hL, hR]
  have hterm4 : 8 * (m.totient : ℝ) ^ 2 * ((2 : ℝ) ^ k * (err_sw + (k : ℝ) * δ_w) / W) ^ 2 /
      ((2 : ℝ) ^ k - 1) ^ 2 ≤ 8 * (C_err + 1) / (m : ℝ) ^ 2 := by
    have heq : 8 * (m.totient : ℝ) ^ 2 * ((2 : ℝ) ^ k * (err_sw + (k : ℝ) * δ_w) / W) ^ 2 /
        ((2 : ℝ) ^ k - 1) ^ 2 =
        8 * ((m.totient : ℝ) * ((2 : ℝ) ^ k * (err_sw + (k : ℝ) * δ_w) / W) /
          ((2 : ℝ) ^ k - 1)) ^ 2 := by field_simp [hW_pos.ne', h2k_s_pos.ne']
    rw [heq]
    have hle1 : (C_err + 1) / (m : ℝ) ^ 2 ≤ 1 := by
      have hm2 : (m : ℝ) ^ 2 = (m : ℝ) ^ (2 : ℝ) := by norm_cast
      rw [hm2, div_le_one (Real.rpow_pos_of_pos hm_pos _)]; linarith [herr_s, hC_err_pos]
    have hsq := pow_le_pow_left₀ (by positivity) hη_slice 2
    have hsq2 : ((C_err + 1) / (m : ℝ) ^ 2) ^ 2 ≤ (C_err + 1) / (m : ℝ) ^ 2 := by
      have hx_nn : 0 ≤ (C_err + 1) / (m : ℝ) ^ 2 := by positivity
      calc ((C_err + 1) / (m : ℝ) ^ 2) ^ 2
          = ((C_err + 1) / (m : ℝ) ^ 2) * ((C_err + 1) / (m : ℝ) ^ 2) := sq _
        _ ≤ 1 * ((C_err + 1) / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hle1 hx_nn
        _ = (C_err + 1) / (m : ℝ) ^ 2 := one_mul _
    calc 8 * ((m.totient : ℝ) * ((2 : ℝ) ^ k * (err_sw + (k : ℝ) * δ_w) / W) /
            ((2 : ℝ) ^ k - 1)) ^ 2
        ≤ 8 * ((C_err + 1) / (m : ℝ) ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ ≤ 8 * ((C_err + 1) / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsq2 (by norm_num)
      _ = 8 * (C_err + 1) / (m : ℝ) ^ 2 := by ring
  have hsl_le_B : (∑ P ∈ (P_all.powersetCard k).filter (fun P ↦ f P = 0), ∏ p ∈ P, w p) /
      elemSym w P_all k ≤ B_sl := by
    rw [hBsl_eq]
    have h32 : 24 * (C_err + 1) / (m : ℝ) ^ 2 + 8 * (C_err + 1) / (m : ℝ) ^ 2 ≤
        100 * (C_err + 1) / (m : ℝ) ^ 2 := by
      rw [← add_div, show 24 * (C_err + 1) + 8 * (C_err + 1) = 32 * (C_err + 1) by ring]
      exact div_le_div_of_nonneg_right (by linarith [hC_err_pos]) (by positivity)
    linarith [hsl, hterm1, hterm3, hterm4, h32]
  subst hw_eq; subst hW_eq
  set pref := ∏ p ∈ P_all, (1 - (1 : ℝ) / (p : ℝ))
  have hpref_nn : 0 ≤ pref := Finset.prod_nonneg fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hP_all p hp).1.two_le
    linarith [(div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith : (1 : ℝ) ≤ p)]
  have hw_nn : ∀ p ∈ P_all, (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hP_all p hp).1.two_le
    exact div_nonneg zero_le_one (by linarith)
  have hZk_pos : 0 < elemSym (fun p : ℕ ↦ (1 : ℝ) / ((p : ℝ) - 1)) P_all k := by
    have h1 := (elemSym_sandwich Finset.Subset.rfl hw_nn hw_le_d hδw_nn (by simp) le_rfl
      hW_ge1 hε1 hε2).1
    exact lt_of_lt_of_le (mul_pos (by linarith [hε_s]) (by positivity)) h1
  have hnum_eq : ∑ P ∈ (P_all.powersetCard k).filter (fun P ↦ f P = 0), primeProb P_all P =
      pref * ∑ P ∈ (P_all.powersetCard k).filter (fun P ↦ f P = 0), ∏ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) := by
    rw [Finset.mul_sum]; rfl
  have hden_eq : ∑ P ∈ P_all.powersetCard k, primeProb P_all P =
      pref * elemSym (fun p : ℕ ↦ (1 : ℝ) / ((p : ℝ) - 1)) P_all k := by
    dsimp [elemSym]; rw [Finset.mul_sum]; rfl
  rw [hnum_eq, hden_eq]
  have hmul := (div_le_iff₀ hZk_pos).mp hsl_le_B
  calc pref * ∑ P ∈ (P_all.powersetCard k).filter (fun P ↦ f P = 0), ∏ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1)
      ≤ pref * (B_sl * elemSym (fun p : ℕ ↦ (1 : ℝ) / ((p : ℝ) - 1)) P_all k) :=
        mul_le_mul_of_nonneg_left hmul hpref_nn
    _ = B_sl * (pref * elemSym (fun p : ℕ ↦ (1 : ℝ) / ((p : ℝ) - 1)) P_all k) := by ring

open Classical in
private lemma part_ii_slice_all {m k₀ k₁ : ℕ} {α η δ₀ C_err err_sw δ_w ε₀ B_sl μ W : ℝ}
    {P_all : Finset ℕ} {w : ℕ → ℝ} {f : Finset ℕ → ℝ}
    (hm10 : 10 ≤ m) (hα_pos : 0 < α) (hη_pos : 0 < η) (hδ₀_pos : 0 < δ₀) (hC_err_pos : 0 < C_err)
    (hη_le_a : η ≤ α / 8) (hexp_gap : 1 + δ₀ / 2 ≤ (α - 3 * η) * Real.log 2)
    (hlog_m_ge : 100 ≤ Real.log (m : ℝ))
    (herr_s : 16 * (C_err + 1) ≤ (m : ℝ) ^ (2 : ℝ))
    (hexp_k1 : 8 * α * Real.log (m : ℝ) * Real.exp (-(m : ℝ) ^ η) ≤ 1 / (m : ℝ) ^ (4 * α + 6))
    (hε_s : ε₀ ≤ 1 / 8) (hε0_pos : 0 < ε₀)
    (hε0_eq : ε₀ = 100 * (α + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2 * Real.exp (-(m : ℝ) ^ η))
    (hδw_eq : δ_w = 4 * Real.exp (-(m : ℝ) ^ η))
    (herr_sw_eq : err_sw = C_err / (m : ℝ) ^ (4 * α + 6))
    (hBsl_eq : B_sl = 16 / (m : ℝ) ^ (δ₀ / 2) + 40 * ε₀ + 100 * (C_err + 1) / (m : ℝ) ^ 2)
    (hP_all : ∀ p ∈ P_all, p.Prime ∧ m < p)
    (hw_eq : w = fun p : ℕ ↦ (1 : ℝ) / ((p : ℝ) - 1))
    (hW_eq : W = ∑ p ∈ P_all, w p)
    (hf_eq : f = fun P ↦ ((P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m)).card : ℝ))
    (hμ_bounds : (α - 2 * η) * Real.log (m : ℝ) ≤ μ ∧ μ ≤ (α - η / 2) * Real.log (m : ℝ))
    (hW_ge_mu : μ ≤ W) (hW_ge1 : 1 ≤ W)
    (hk0_ge2 : 2 ≤ k₀) (hk0_ceil : (α - 3 * η) * Real.log (m : ℝ) ≤ (k₀ : ℝ))
    (hk1_le : (k₁ : ℝ) ≤ 2 * α * Real.log (m : ℝ))
    (hw_le_d : ∀ p ∈ P_all, w p ≤ δ_w)
    (hS2_le : ∑ p ∈ P_all, (w p) ^ 2 ≤ 32 * Real.exp (-(m : ℝ) ^ η))
    (hAP_all : ∀ r : ℕ, r.Coprime m →
      |(∑ q ∈ P_all.filter (fun q ↦ q % m = r % m), w q) - W / (m.totient : ℝ)| ≤ err_sw) :
    ∀ k ∈ Finset.Icc k₀ k₁,
      ∑ P ∈ (P_all.powersetCard k).filter (fun P ↦ f P = 0), primeProb P_all P ≤
        B_sl * ∑ P ∈ P_all.powersetCard k, primeProb P_all P := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  subst hW_eq; subst hw_eq; subst hf_eq; subst hε0_eq; subst hδw_eq; subst herr_sw_eq; subst hBsl_eq
  set w : ℕ → ℝ := fun p ↦ 1 / ((p : ℝ) - 1)
  set W := ∑ p ∈ P_all, w p
  set δ_w : ℝ := 4 * Real.exp (-(m : ℝ) ^ η)
  set ε₀ : ℝ := 100 * (α + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2 * Real.exp (-(m : ℝ) ^ η)
  set err_sw := C_err / (m : ℝ) ^ (4 * α + 6)
  set B_sl : ℝ := 16 / (m : ℝ) ^ (δ₀ / 2) + 40 * ε₀ + 100 * (C_err + 1) / (m : ℝ) ^ 2
  set f : Finset ℕ → ℝ := fun P ↦ ((P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m)).card : ℝ)
  intro k hk
  rcases Finset.mem_Icc.mp hk with ⟨hk_lo, hk_hi⟩
  have hk_ge2 : 2 ≤ k := hk0_ge2.trans hk_lo
  have hk_r_le : (k : ℝ) ≤ 2 * α * Real.log (m : ℝ) := (Nat.cast_le.mpr hk_hi).trans hk1_le
  have hε1 : (∑ p ∈ P_all, (w p) ^ 2) / 2 * (k : ℝ) ^ 2 / W ^ 2 ≤ ε₀ / 2 := by
    have hk_div_W : (k : ℝ) / W ≤ 4 := by
      have hW_lo : (α / 2) * Real.log (m : ℝ) ≤ W := by
        have : (α - 2 * η) * Real.log (m : ℝ) ≥ (α / 2) * Real.log (m : ℝ) := by
          nlinarith [hη_le_a, hlog_m_ge]
        linarith [hμ_bounds.1, hW_ge_mu, this]
      rw [div_le_iff₀ (by linarith [hW_ge1])]
      nlinarith [hk_r_le, hW_lo]
    have hkW_sq : (k : ℝ) ^ 2 / W ^ 2 ≤ 16 := by
      rw [← div_pow]; have := pow_le_pow_left₀ (by positivity) hk_div_W 2; norm_num at this; exact this
    have heq : (∑ p ∈ P_all, (w p) ^ 2) / 2 * (k : ℝ) ^ 2 / W ^ 2 =
        ((∑ p ∈ P_all, (w p) ^ 2) / 2) * ((k : ℝ) ^ 2 / W ^ 2) := by ring
    rw [heq]
    have hbd : ((∑ p ∈ P_all, (w p) ^ 2) / 2) * ((k : ℝ) ^ 2 / W ^ 2) ≤
        256 * Real.exp (-(m : ℝ) ^ η) := by
      have := mul_le_mul (by linarith [hS2_le] : (∑ p ∈ P_all, (w p) ^ 2) / 2 ≤ 16 * Real.exp (-(m : ℝ) ^ η))
        hkW_sq (by positivity) (by positivity)
      linarith
    have hge256 : 256 ≤ 50 * (α + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2 :=
      calc (256 : ℝ) ≤ 50 * 1 * 100 := by norm_num
        _ ≤ 50 * (α + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2 :=
            mul_le_mul (by
              have : (1 : ℝ) ≤ (α + 1) ^ 2 := by
                have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ α + 1) 2
                simpa using this
              linarith)
              (by
                have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hlog_m_ge 2
                linarith)
              (by norm_num) (by positivity)
    calc ((∑ p ∈ P_all, (w p) ^ 2) / 2) * ((k : ℝ) ^ 2 / W ^ 2)
        ≤ 256 * Real.exp (-(m : ℝ) ^ η) := hbd
      _ ≤ 50 * (α + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2 * Real.exp (-(m : ℝ) ^ η) :=
          mul_le_mul_of_nonneg_right hge256 (Real.exp_pos _).le
      _ = ε₀ / 2 := by dsimp [ε₀]; ring
  have hε2 : (k : ℝ) * ((k : ℝ) + 2) * δ_w / W ≤ ε₀ / 2 := by
    have hk2 : (k : ℝ) + 2 ≤ 3 * (α + 1) * Real.log (m : ℝ) := by
      have h1 : (2 : ℝ) ≤ (α + 1) * Real.log (m : ℝ) :=
        calc (2 : ℝ) ≤ 1 * 100 := by norm_num
          _ ≤ (α + 1) * Real.log (m : ℝ) := mul_le_mul (by linarith) hlog_m_ge (by norm_num) (by linarith)
      have h2 : 2 * α * Real.log (m : ℝ) ≤ 2 * (α + 1) * Real.log (m : ℝ) := by
        have := mul_le_mul_of_nonneg_right (by linarith : 2 * α ≤ 2 * (α + 1)) (by linarith : (0 : ℝ) ≤ Real.log (m : ℝ))
        linarith
      linarith [hk_r_le, h1, h2]
    have hk_div_W : (k : ℝ) / W ≤ 4 := by
      have hW_lo : (α / 2) * Real.log (m : ℝ) ≤ W := by
        have hsub : (α / 2) * Real.log (m : ℝ) ≤ (α - 2 * η) * Real.log (m : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith [hη_le_a]) (by linarith)
        linarith [hμ_bounds.1, hW_ge_mu, hsub]
      rw [div_le_iff₀ (by linarith [hW_ge1])]
      linarith [hk_r_le, hW_lo]
    calc (k : ℝ) * ((k : ℝ) + 2) * δ_w / W
        = ((k : ℝ) / W) * (((k : ℝ) + 2) * δ_w) := by ring
      _ ≤ 4 * (3 * (α + 1) * Real.log (m : ℝ) * δ_w) :=
          mul_le_mul hk_div_W (mul_le_mul_of_nonneg_right hk2 (by positivity))
            (by positivity) (by norm_num)
      _ = 48 * (α + 1) * Real.log (m : ℝ) * Real.exp (-(m : ℝ) ^ η) := by dsimp [δ_w]; ring
      _ ≤ ε₀ / 2 := by
          dsimp [ε₀]
          have h1 : 48 ≤ 50 * (α + 1) * Real.log (m : ℝ) :=
            calc (48 : ℝ) ≤ 50 * 1 * 100 := by norm_num
              _ ≤ 50 * (α + 1) * Real.log (m : ℝ) :=
                  mul_le_mul (by linarith) hlog_m_ge (by norm_num) (by linarith)
          have hmul := mul_le_mul_of_nonneg_right h1
            (by positivity : 0 ≤ (α + 1) * Real.log (m : ℝ) * Real.exp (-(m : ℝ) ^ η))
          linarith
  have h2k_lo : (m : ℝ) ^ (1 + δ₀ / 2) ≤ (2 : ℝ) ^ k := by
    have hk_ge : (α - 3 * η) * Real.log (m : ℝ) ≤ (k : ℝ) :=
      hk0_ceil.trans (Nat.cast_le.mpr hk_lo)
    rw [Real.rpow_def_of_pos hm_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.mpr ?_
    calc Real.log (m : ℝ) * (1 + δ₀ / 2)
        ≤ Real.log (m : ℝ) * ((α - 3 * η) * Real.log 2) := mul_le_mul_of_nonneg_left hexp_gap (by linarith)
      _ = Real.log 2 * ((α - 3 * η) * Real.log (m : ℝ)) := by ring
      _ ≤ Real.log 2 * (k : ℝ) := mul_le_mul_of_nonneg_left hk_ge (Real.log_pos one_lt_two).le
  have h2k_sub_ge : (1 / 2) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) ^ (1 + δ₀ / 2) := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      exact hm2.trans (by
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m))
          (by linarith [hδ₀_pos] : (1 : ℝ) ≤ 1 + δ₀ / 2))
    linarith [h2k_lo]
  have hkδ_le : (k : ℝ) * δ_w ≤ 1 / (m : ℝ) ^ (4 * α + 6) := by
    calc (k : ℝ) * δ_w ≤ (2 * α * Real.log (m : ℝ)) * (4 * Real.exp (-(m : ℝ) ^ η)) :=
          mul_le_mul_of_nonneg_right hk_r_le (by positivity)
      _ = 8 * α * Real.log (m : ℝ) * Real.exp (-(m : ℝ) ^ η) := by ring
      _ ≤ 1 / (m : ℝ) ^ (4 * α + 6) := hexp_k1
  have hη1_small : (m : ℝ) * ((2 : ℝ) ^ k * (err_sw + (k : ℝ) * δ_w) / W) / ((2 : ℝ) ^ k - 1) ≤
      (C_err + 1) / (m : ℝ) ^ 2 :=
    slice_eta_small hm10 hα_pos hC_err_pos hW_ge1 h2k_sub_ge rfl hkδ_le (by positivity)
  have hφ_le_m : (m.totient : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.totient_le m
  have hφ_pos : (0 : ℝ) < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hη_slice : (m.totient : ℝ) * ((2 : ℝ) ^ k * (err_sw + (k : ℝ) * δ_w) / W) /
      ((2 : ℝ) ^ k - 1) ≤ (C_err + 1) / (m : ℝ) ^ 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hφ_le_m (by positivity))
      (by linarith [h2k_sub_ge, h2k_lo, Real.rpow_pos_of_pos hm_pos (1 + δ₀ / 2)])).trans hη1_small
  have herr_cond : (2 : ℝ) ^ k * (err_sw + (k : ℝ) * δ_w) / W ≤
      ((2 : ℝ) ^ k - 1) / (8 * (m.totient : ℝ)) := by
    have h1 : (C_err + 1) / (m : ℝ) ^ 2 ≤ 1 / 8 := by
      have hm2 : (m : ℝ) ^ 2 = (m : ℝ) ^ (2 : ℝ) := by norm_cast
      rw [hm2, div_le_div_iff₀ (Real.rpow_pos_of_pos hm_pos _) (by norm_num)]; linarith [herr_s]
    have h2 := hη_slice.trans h1
    have h2k_s_pos : 0 < (2 : ℝ) ^ k - 1 := by
      linarith [h2k_sub_ge, h2k_lo, Real.rpow_pos_of_pos hm_pos (1 + δ₀ / 2)]
    rw [div_le_iff₀ h2k_s_pos] at h2
    rw [le_div_iff₀ (by positivity)]; linarith
  have hδw_nn : 0 ≤ δ_w := by positivity
  have herr_sw_nn : 0 ≤ err_sw := by positivity
  have hsl : (∑ P ∈ (P_all.powersetCard k).filter (fun P ↦ f P = 0), ∏ p ∈ P, w p) /
      elemSym w P_all k ≤
      4 * (m.totient : ℝ) / ((2 : ℝ) ^ k - 1) + 40 * ε₀ +
        24 * (m.totient : ℝ) * ((2 : ℝ) ^ k * (err_sw + (k : ℝ) * δ_w) / W) / ((2 : ℝ) ^ k - 1) +
        8 * (m.totient : ℝ) ^ 2 * ((2 : ℝ) ^ k * (err_sw + (k : ℝ) * δ_w) / W) ^ 2 /
          ((2 : ℝ) ^ k - 1) ^ 2 :=
    slice_zero_prob_le (m := m) (k := k) (by omega) hk_ge2 hP_all hw_le_d
      hδw_nn herr_sw_nn hW_ge1 hε0_pos hε_s hε1 hε2 hAP_all herr_cond
  exact slice_tail_to_primeProb hm10 hC_err_pos (by linarith [hW_ge1]) herr_s hε_s rfl
    hP_all rfl rfl hW_ge1 hδw_nn herr_sw_nn hw_le_d hε1 hε2 hφ_le_m h2k_lo h2k_sub_ge hη_slice hsl


open Classical in
private lemma part_ii_notQ_le {m k₀ k₁ M : ℕ} {P_all : Finset ℕ} {f : Finset ℕ → ℝ} {Q : ℕ → Prop}
    [DecidablePred Q]
    (hf_nn : ∀ P, 0 ≤ f P)
    (hP_all : ∀ p ∈ P_all, p.Prime ∧ m < p) (hM_eq : M = ∏ p ∈ P_all, p)
    (hQ_iff : ∀ n, Q n ↔ k₀ ≤ (P_all.filter (· ∣ n)).card ∧ (P_all.filter (· ∣ n)).card ≤ k₁ ∧
      0 < f (P_all.filter (· ∣ n))) :
    (((Finset.range M).filter (fun n ↦ ¬ Q n)).card : ℝ) / (M : ℝ) ≤
      (∑ P ∈ P_all.powerset.filter (fun P ↦ P.card < k₀ ∨ k₁ < P.card), primeProb P_all P) +
      ∑ k ∈ Finset.Icc k₀ k₁,
        ∑ P ∈ (P_all.powersetCard k).filter (fun P ↦ f P = 0), primeProb P_all P := by
  subst hM_eq
  set M := ∏ p ∈ P_all, p
  let badTail := P_all.powerset.filter (fun P ↦ P.card < k₀ ∨ k₁ < P.card)
  let badSlice (k : ℕ) := (P_all.powersetCard k).filter (fun P ↦ f P = 0)
  have hsub : (Finset.range M).filter (fun n ↦ ¬ Q n) ⊆
      (badTail.biUnion fun P ↦ (Finset.range M).filter (fun n ↦ ∀ p ∈ P_all, p ∣ n ↔ p ∈ P)) ∪
      ((Finset.Icc k₀ k₁).biUnion fun k ↦
        (badSlice k).biUnion fun P ↦ (Finset.range M).filter (fun n ↦ ∀ p ∈ P_all, p ∣ n ↔ p ∈ P)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnR, hnQ⟩
    rw [hQ_iff] at hnQ
    let P := P_all.filter (· ∣ n)
    have hev : n ∈ (Finset.range M).filter (fun n ↦ ∀ p ∈ P_all, p ∣ n ↔ p ∈ P) :=
      Finset.mem_filter.mpr ⟨hnR, fun p hp ↦ by simp [P, hp]⟩
    by_cases hrange : k₀ ≤ P.card ∧ P.card ≤ k₁
    · have hf0 : f P = 0 := by
        have hnn : 0 ≤ f P := hf_nn P
        by_contra hne; exact hnQ ⟨hrange.1, hrange.2, lt_of_le_of_ne hnn (Ne.symm hne)⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨P.card,
        Finset.mem_Icc.mpr hrange, Finset.mem_biUnion.mpr ⟨P,
          Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩, hf0⟩, hev⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨P,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), by omega⟩, hev⟩)
  calc _ ≤ (∑ P ∈ badTail, (((Finset.range M).filter (fun n ↦ ∀ p ∈ P_all, p ∣ n ↔ p ∈ P)).card : ℝ)) / (M : ℝ) +
            (∑ k ∈ Finset.Icc k₀ k₁, ∑ P ∈ badSlice k,
              (((Finset.range M).filter (fun n ↦ ∀ p ∈ P_all, p ∣ n ↔ p ∈ P)).card : ℝ)) / (M : ℝ) := by
          have hc1 : ((Finset.range M).filter (fun n ↦ ¬ Q n)).card ≤
              (∑ P ∈ badTail, ((Finset.range M).filter (fun n ↦ ∀ p ∈ P_all, p ∣ n ↔ p ∈ P)).card) +
              ∑ k ∈ Finset.Icc k₀ k₁, ∑ P ∈ badSlice k,
                ((Finset.range M).filter (fun n ↦ ∀ p ∈ P_all, p ∣ n ↔ p ∈ P)).card :=
            (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add Finset.card_biUnion_le
                (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))))
          rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hc1) (Nat.cast_nonneg _)
    _ = _ := by
          rw [Finset.sum_div, Finset.sum_div]
          congr 1
          · exact Finset.sum_congr rfl fun P hP ↦
              card_primeEvent_div_eq_primeProb (fun p hp ↦ (hP_all p hp).1)
                (Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1)
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun P hP ↦
              card_primeEvent_div_eq_primeProb (fun p hp ↦ (hP_all p hp).1)
                (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).1

open Classical in
private lemma sum_slices_le_of_each {k₀ k₁ : ℕ} {P_all : Finset ℕ} {m : ℕ}
    {f : Finset ℕ → ℝ} {B_sl : ℝ} (hB_sl_nn : 0 ≤ B_sl)
    (hP_all : ∀ p ∈ P_all, p.Prime ∧ m < p)
    (hslice_all : ∀ k ∈ Finset.Icc k₀ k₁,
      ∑ P ∈ (P_all.powersetCard k).filter (fun P ↦ f P = 0), primeProb P_all P ≤
        B_sl * ∑ P ∈ P_all.powersetCard k, primeProb P_all P) :
    ∑ k ∈ Finset.Icc k₀ k₁,
      ∑ P ∈ (P_all.powersetCard k).filter (fun P ↦ f P = 0), primeProb P_all P ≤ B_sl := by
  calc _ ≤ ∑ k ∈ Finset.Icc k₀ k₁, B_sl * ∑ P ∈ P_all.powersetCard k, primeProb P_all P :=
          Finset.sum_le_sum hslice_all
    _ = B_sl * ∑ k ∈ Finset.Icc k₀ k₁, ∑ P ∈ P_all.powersetCard k, primeProb P_all P := by
          rw [← Finset.mul_sum]
    _ ≤ B_sl * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hB_sl_nn
          have hdisj : ((Finset.Icc k₀ k₁ : Set ℕ)).PairwiseDisjoint (fun k ↦ P_all.powersetCard k) :=
            fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun P h1 h2 ↦
              hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
          rw [← Finset.sum_biUnion hdisj]
          calc _ ≤ ∑ P ∈ P_all.powerset, primeProb P_all P :=
                  Finset.sum_le_sum_of_subset_of_nonneg (fun P hP ↦ by
                    obtain ⟨_, _, hPc⟩ := Finset.mem_biUnion.mp hP
                    exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hPc).1)
                    fun P hP _ ↦ primeProb_nonneg_of_subset (fun p hp ↦ (hP_all p hp).1)
                      (Finset.mem_powerset.mp hP)
            _ = 1 := sum_primeProb_eq_one (fun p hp ↦ (hP_all p hp).1)
    _ = B_sl := mul_one _

open Classical in
private lemma part_ii_Q_and_tail {m z k₀ k₁ : ℕ} {α η μ : ℝ} {P_all : Finset ℕ}
    (hm10 : 10 ≤ m) (hα_pos : 0 < α) (hη_pos : 0 < η) (hz_pos : 0 < z)
    (hlog_m_ge : 100 ≤ Real.log (m : ℝ))
    (h10 : 10 ≤ η * Real.log (m : ℝ))
    (hP_all : ∀ p ∈ P_all, p.Prime ∧ m < p)
    (hP_le_z : ∀ p ∈ P_all, p ≤ z)
    (hμ_eq : μ = ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ))
    (hμ_bounds : (α - 2 * η) * Real.log (m : ℝ) ≤ μ ∧ μ ≤ (α - η / 2) * Real.log (m : ℝ))
    (hk0_eq : k₀ = ⌈(α - 3 * η) * Real.log (m : ℝ)⌉₊)
    (hk1_eq : k₁ = ⌊2 * α * Real.log (m : ℝ)⌋₊)
    (hk0_nn : 0 ≤ (α - 3 * η) * Real.log (m : ℝ))
    (hzk1_lt : (z : ℝ) ^ k₁ < Real.exp ((m : ℝ) ^ α)) :
    let f : Finset ℕ → ℝ := fun P ↦ ((P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m)).card : ℝ)
    1 - deltaVal m α ≤
      4 * α / (η ^ 2 * Real.log (m : ℝ)) +
      ∑ k ∈ Finset.Icc k₀ k₁,
        ∑ P ∈ (P_all.powersetCard k).filter (fun P ↦ f P = 0), primeProb P_all P := by
  intro f
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  set M := ∏ p ∈ P_all, p
  have hM_pos : 0 < M := Finset.prod_pos fun p hp ↦ (hP_all p hp).1.pos
  let Q (n : ℕ) : Prop :=
    let P := P_all.filter (· ∣ n)
    k₀ ≤ P.card ∧ P.card ≤ k₁ ∧ 0 < f P
  have hQ_per : ∀ n, Q (n + M) ↔ Q n := fun n ↦ by
    have hf : P_all.filter (· ∣ n + M) = P_all.filter (· ∣ n) := by
      ext p; simp only [Finset.mem_filter]
      refine and_congr_right fun hp ↦ ?_
      have hd := Finset.dvd_prod_of_mem id hp
      exact ⟨fun h ↦ (Nat.dvd_add_left hd).mp h, fun h ↦ Nat.dvd_add h hd⟩
    simp [Q, hf]
  have hQ_sub : ∀ n, Q n → n ∈ targetSet m α := by
    intro n ⟨_, hle, hf_pos⟩
    have hcard_pos : 0 < ((P_all.filter (· ∣ n)).powerset.filter
        (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m)).card := by
      dsimp [f] at hf_pos; exact_mod_cast hf_pos
    obtain ⟨S, hS⟩ := Finset.card_pos.mp hcard_pos
    rcases Finset.mem_filter.mp hS with ⟨hSP, hSne, hmod⟩
    have hS_sub : S ⊆ P_all.filter (· ∣ n) := Finset.mem_powerset.mp hSP
    set d := ∏ p ∈ S, p
    have hd1 : 1 < d := by
      obtain ⟨p, hp⟩ := hSne
      have hp_gt : 1 < p := (hP_all p (Finset.mem_filter.mp (hS_sub hp)).1).1.one_lt
      exact lt_of_lt_of_le hp_gt (Nat.le_of_dvd (Finset.prod_pos fun q hq ↦
        (hP_all q (Finset.mem_filter.mp (hS_sub hq)).1).1.pos) (Finset.dvd_prod_of_mem id hp))
    have hd_lt : (d : ℝ) < Real.exp ((m : ℝ) ^ α) := by
      have hprod_le : ∀ T : Finset ℕ, (∀ p ∈ T, p ≤ z) → ∏ p ∈ T, p ≤ z ^ T.card := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert a T ha ih =>
          intro hall
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          exact Nat.mul_le_mul (hall a (Finset.mem_insert_self a T))
            (ih fun p hp ↦ hall p (Finset.mem_insert_of_mem hp))
      have hd_le : d ≤ z ^ k₁ :=
        (hprod_le S fun p hp ↦ hP_le_z p (Finset.mem_filter.mp (hS_sub hp)).1).trans
          (Nat.pow_le_pow_right hz_pos ((Finset.card_le_card hS_sub).trans hle))
      exact (by exact_mod_cast hd_le : (d : ℝ) ≤ (z : ℝ) ^ k₁).trans_lt hzk1_lt
    have hd_dvd : d ∣ n := by
      have hdvd_ind : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ∣ n) → (∏ p ∈ T, p) ∣ n := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert a T ha ih =>
          intro hall
          rw [Finset.prod_insert ha]
          have ha_pr := (hall a (Finset.mem_insert_self a T)).1
          have ha_dvd := (hall a (Finset.mem_insert_self a T)).2
          have hcop : a.Coprime (∏ p ∈ T, p) := Nat.Coprime.prod_right fun p hp ↦
            (Nat.coprime_primes ha_pr (hall p (Finset.mem_insert_of_mem hp)).1).mpr
              (fun heq ↦ ha (heq ▸ hp))
          exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd (ih fun p hp ↦ hall p (Finset.mem_insert_of_mem hp))
      exact hdvd_ind S fun p hp ↦
        ⟨(hP_all p (Finset.mem_filter.mp (hS_sub hp)).1).1, (Finset.mem_filter.mp (hS_sub hp)).2⟩
    exact ⟨d, hmod, ⟨by exact_mod_cast hd1, hd_lt⟩, hd_dvd⟩
  -- `1 - deltaVal m α ≤ P(not Q)`
  have hle_delta := le_deltaVal_of_periodic hM_pos hQ_per hQ_sub
  have hcompl : 1 - (((Finset.range M).filter Q).card : ℝ) / (M : ℝ) =
      (((Finset.range M).filter (fun n ↦ ¬ Q n)).card : ℝ) / (M : ℝ) := by
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.range M) (p := Q)
    rw [Finset.card_range] at htot
    have hcast : (((Finset.range M).filter Q).card : ℝ) +
        (((Finset.range M).filter (fun n ↦ ¬ Q n)).card : ℝ) = (M : ℝ) := by exact_mod_cast htot
    have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    field_simp [hM_r.ne']; linarith
  have hnotQ_eq : (((Finset.range M).filter (fun n ↦ ¬ Q n)).card : ℝ) / (M : ℝ) ≤
      (∑ P ∈ P_all.powerset.filter (fun P ↦ P.card < k₀ ∨ k₁ < P.card), primeProb P_all P) +
      ∑ k ∈ Finset.Icc k₀ k₁,
        ∑ P ∈ (P_all.powersetCard k).filter (fun P ↦ f P = 0), primeProb P_all P :=
    part_ii_notQ_le (f := f) (fun _ ↦ Nat.cast_nonneg _) hP_all rfl (fun _ ↦ Iff.rfl)
  -- Tail probability bound
  have htail_bd : ∑ P ∈ P_all.powerset.filter (fun P ↦ P.card < k₀ ∨ k₁ < P.card), primeProb P_all P ≤
      4 * α / (η ^ 2 * Real.log (m : ℝ)) := by
    have hgap_t : (η / 2) * Real.log (m : ℝ) ≤ min (μ - (k₀ : ℝ)) ((k₁ : ℝ) - μ) := by
      have hk0_hi : (k₀ : ℝ) ≤ (α - 3 * η) * Real.log (m : ℝ) + 1 := by
        rw [hk0_eq]; exact (Nat.ceil_lt_add_one hk0_nn).le
      have hk1_lo : 2 * α * Real.log (m : ℝ) - 1 ≤ (k₁ : ℝ) := by
        rw [hk1_eq]; linarith [Nat.lt_floor_add_one (2 * α * Real.log (m : ℝ))]
      exact le_min (by linarith [hμ_bounds.1, hk0_hi, h10])
        (by
          have hα_l : 0 ≤ α * Real.log (m : ℝ) := mul_nonneg hα_pos.le (by linarith)
          have hη_l : 0 ≤ η * Real.log (m : ℝ) := mul_nonneg hη_pos.le (by linarith)
          linarith [hμ_bounds.2, hk1_lo, hα_l, hη_l])
    have hsub_t : P_all.powerset.filter (fun P ↦ P.card < k₀ ∨ k₁ < P.card) ⊆
        P_all.powerset.filter (fun P ↦ (η / 2) * Real.log (m : ℝ) ≤ |(P.card : ℝ) - μ|) := fun P hP ↦ by
      rcases Finset.mem_filter.mp hP with ⟨hPm, hlt | hgt⟩
      · have hc : (P.card : ℝ) < (k₀ : ℝ) := Nat.cast_lt.mpr hlt
        exact Finset.mem_filter.mpr ⟨hPm, ((hgap_t.trans (min_le_left _ _)).trans (by linarith)).trans (neg_le_abs _)⟩
      · have hc : (k₁ : ℝ) < (P.card : ℝ) := Nat.cast_lt.mpr hgt
        exact Finset.mem_filter.mpr ⟨hPm, ((hgap_t.trans (min_le_right _ _)).trans (by linarith)).trans (le_abs_self _)⟩
    calc _ ≤ ∑ P ∈ P_all.powerset.filter (fun P ↦ (η / 2) * Real.log (m : ℝ) ≤ |(P.card : ℝ) - μ|),
              primeProb P_all P :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_t fun P hP _ ↦
              primeProb_nonneg_of_subset (fun p hp ↦ (hP_all p hp).1) (Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1)
      _ ≤ μ / ((η / 2) * Real.log (m : ℝ)) ^ 2 := by
            rw [hμ_eq]
            exact primeProb_card_tail_le (fun p hp ↦ (hP_all p hp).1) (by positivity)
      _ ≤ (α * Real.log (m : ℝ)) / ((η / 2) * Real.log (m : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith [hμ_bounds.2, hη_pos, hlog_m_ge]) (by positivity)
      _ = 4 * α / (η ^ 2 * Real.log (m : ℝ)) := by
            field_simp [hη_pos.ne', show Real.log (m : ℝ) ≠ 0 by linarith]; ring

  exact ((sub_le_sub_left hle_delta 1).trans_eq hcompl).trans (hnotQ_eq.trans (add_le_add htail_bd le_rfl))

/-- Main proof of `Erdos697.erdos_697.parts.ii`: `1 / log 2 < α → δ(·, α) → 1`. -/
theorem erdos_697_part_ii_proof {α : ℝ} (hα : 1 / Real.log (2 : ℝ) < α) :
    Tendsto (fun m : ℕ ↦ deltaVal m α) atTop (𝓝 1) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hαl2 : 1 < α * Real.log 2 := by
    have := (div_lt_iff₀ hlog2_pos).mp hα; linarith
  have hα_pos : 0 < α := by nlinarith [hlog2_pos]
  let δ₀ : ℝ := α * Real.log 2 - 1
  have hδ₀_pos : 0 < δ₀ := by linarith
  let η : ℝ := min (α / 8) (min (1 / 8) (δ₀ / (16 * (α + 1))))
  have hη_pos : 0 < η := by positivity
  have hη_le_a : η ≤ α / 8 := min_le_left _ _
  have hη_le_1 : η ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_d : η ≤ δ₀ / (16 * (α + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hexp_gap : 1 + δ₀ / 2 ≤ (α - 3 * η) * Real.log 2 := by
    have hl2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h1 : η * (16 * (α + 1)) ≤ δ₀ := (le_div_iff₀ (by linarith)).mp hη_le_d
    nlinarith [hl2_le1, h1, hα_pos, hη_pos]
  let A_exp : ℕ := ⌈(4 * α + 6) / η⌉₊ + 1
  have hA_pos : (0 : ℝ) < (A_exp : ℝ) := by positivity
  have hηA : 4 * α + 6 ≤ η * (A_exp : ℝ) := by
    have h1 : (4 * α + 6) / η ≤ (A_exp : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have := (div_le_iff₀ hη_pos).mp h1; linarith
  obtain ⟨C_sw, hC_sw_pos, hSW⟩ := exists_sum_primes_Ioc_mod_inv_sub_one_approx (A_exp : ℝ) hA_pos
  obtain ⟨B_M, hMert⟩ := exists_mertens_second
  -- Show `1 - deltaVal m α ≤ B_tot m → 0`.
  let C_err : ℝ := 2 * (C_sw * (2 : ℝ) ^ A_exp + 1)
  have hC_err_pos : 0 < C_err := by positivity
  let B_tot (m : ℕ) : ℝ :=
    4 * α / (η ^ 2 * Real.log (m : ℝ)) +
    16 / (m : ℝ) ^ (δ₀ / 2) +
    4000 * (α + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2 * Real.exp (-(m : ℝ) ^ η) +
    100 * (C_err + 1) / (m : ℝ) ^ 2
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hmη := (tendsto_rpow_atTop hη_pos).comp hnat
  have hB_tend : Tendsto B_tot atTop (𝓝 0) := part_ii_B_tendsto hη_pos hδ₀_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hB_tend)
    tendsto_const_nhds ?_ (Eventually.of_forall fun m ↦ deltaVal_le_one m α)
  -- Eventual lower bound `1 - B_tot m ≤ deltaVal m α`
  let C_mert : ℝ := 4 * (Real.log 4 + 4) / Real.log 2 + 2 * |B_M| + 8
  have hev_log : ∀ᶠ m : ℕ in atTop,
      max 100 (max (10 / η) (2 * C_mert / η + 2 * (2 * α + 1) / η)) ≤ Real.log (m : ℝ) :=
    hlog.eventually_ge_atTop _
  have hev_mη : ∀ᶠ m : ℕ in atTop,
      max 100 (max (2 * Real.log 2 + 4) (2 ^ (A_exp + 2) + 4)) ≤ (m : ℝ) ^ η :=
    hmη.eventually_ge_atTop _
  obtain ⟨hev_z0_gt_m, hev_sqrt_z0, hev_z_gt_z0, hev_log_m_pow, hev_err_small, hev_exp_k1, hev_eps_small⟩ :=
    part_ii_eventually hα_pos hη_pos hη_le_a C_err
  filter_upwards [eventually_ge_atTop (10 : ℕ), hev_log, hev_mη, hev_z0_gt_m,
    hev_sqrt_z0, hev_z_gt_z0, hev_log_m_pow, hev_err_small, hev_exp_k1, hev_eps_small] with
    m hm10 hlog_big hmη_big hz0_m hsq_z0 hz_z0 hlog_mp herr_s hexp_k1 hε_s
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog_m_ge : 100 ≤ Real.log (m : ℝ) := (le_max_left _ _).trans hlog_big
  have hmη_ge : 100 ≤ (m : ℝ) ^ η := (le_max_left _ _).trans hmη_big
  set z₀ : ℕ := ⌊Real.exp ((m : ℝ) ^ η)⌋₊
  set z : ℕ := ⌊Real.exp ((m : ℝ) ^ α / (2 * α * Real.log (m : ℝ) + 1))⌋₊
  set P_all : Finset ℕ := (Finset.Ioc z₀ z).filter Nat.Prime
  set k₀ : ℕ := ⌈(α - 3 * η) * Real.log (m : ℝ)⌉₊
  set k₁ : ℕ := ⌊2 * α * Real.log (m : ℝ)⌋₊
  set w : ℕ → ℝ := fun p ↦ 1 / ((p : ℝ) - 1)
  set μ : ℝ := ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)
  set W : ℝ := ∑ p ∈ P_all, w p
  -- Basic parameter inequalities
  have hz0_ge_half : Real.exp ((m : ℝ) ^ η) / 2 ≤ (z₀ : ℝ) := by
    have := Nat.lt_floor_add_one (Real.exp ((m : ℝ) ^ η))
    have : 2 ≤ Real.exp ((m : ℝ) ^ η) := by linarith [Real.add_one_le_exp ((m : ℝ) ^ η)]
    linarith
  have hz0_gt_m : m < z₀ := by
    have h1 : (m : ℝ) ≤ (z₀ : ℝ) := by linarith [hz0_m, hz0_ge_half]
    have h2 : (m : ℝ) < (z₀ : ℝ) := by
      have : 2 * (m : ℝ) ≤ Real.exp ((m : ℝ) ^ η) := hz0_m
      have : Real.exp ((m : ℝ) ^ η) - 1 < (z₀ : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp ((m : ℝ) ^ η))]
      linarith [show (1 : ℝ) < (m : ℝ) by exact_mod_cast (by omega : 1 < m)]
    exact_mod_cast h2
  have hz0_ge3 : 3 ≤ z₀ := by omega
  have hlog_z0_ge : (m : ℝ) ^ η / 2 ≤ Real.log (z₀ : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hz0_ge_half
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
    have h2 : 2 * Real.log 2 ≤ (m : ℝ) ^ η :=
      (by linarith [le_max_left (2 * Real.log 2 + 4) (2 ^ (A_exp + 2) + 4)] :
        2 * Real.log 2 ≤ max (2 * Real.log 2 + 4) (2 ^ (A_exp + 2) + 4)).trans
        ((le_max_right _ _).trans hmη_big)
    linarith
  have hz0_le_z : z₀ ≤ z := Nat.floor_mono (Real.exp_le_exp.mpr (by linarith [hz_z0, hmη_ge]))
  have hP_all : ∀ p ∈ P_all, p.Prime ∧ m < p := fun p hp ↦
    ⟨(Finset.mem_filter.mp hp).2, lt_trans hz0_gt_m (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1⟩
  have hz_ge_half : Real.exp ((m : ℝ) ^ α / (2 * α * Real.log (m : ℝ) + 1)) / 2 ≤ (z : ℝ) := by
    have := Nat.lt_floor_add_one (Real.exp ((m : ℝ) ^ α / (2 * α * Real.log (m : ℝ) + 1)))
    have : 2 ≤ Real.exp ((m : ℝ) ^ α / (2 * α * Real.log (m : ℝ) + 1)) := by
      linarith [Real.add_one_le_exp ((m : ℝ) ^ α / (2 * α * Real.log (m : ℝ) + 1)), hz_z0, hmη_ge]
    linarith
  -- Compute `μ = (α - η) log m - log(2α log m + 1) + O(1)`
  have hμ_bounds : (α - 2 * η) * Real.log (m : ℝ) ≤ μ ∧ μ ≤ (α - η / 2) * Real.log (m : ℝ) := by
    have hlog_z_hi : Real.log (z : ℝ) ≤ (m : ℝ) ^ α / (2 * α * Real.log (m : ℝ) + 1) := by
      have := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < z)) (Nat.floor_le (Real.exp_pos _).le)
      rwa [Real.log_exp] at this
    have hlog_z_lo : (m : ℝ) ^ α / (2 * α * Real.log (m : ℝ) + 1) - Real.log 2 ≤ Real.log (z : ℝ) := by
      have := Real.log_le_log (by positivity) hz_ge_half
      rwa [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at this
    have hlog_z0_hi : Real.log (z₀ : ℝ) ≤ (m : ℝ) ^ η := by
      have := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < z₀)) (Nat.floor_le (Real.exp_pos _).le)
      rwa [Real.log_exp] at this
    have hC_half : C_mert ≤ (η / 2) * Real.log (m : ℝ) := by
      have h1 : 2 * C_mert / η ≤ Real.log (m : ℝ) := by
        have := ((le_max_right _ _).trans (le_max_right _ _)).trans hlog_big
        have hnn : 0 ≤ 2 * (2 * α + 1) / η := by positivity
        linarith
      have h2 := (div_le_iff₀ hη_pos).mp h1; linarith
    exact mertens_interval_bounds hm10 hα_pos hMert hz0_ge3 hz0_le_z hmη_ge
      hz_z0 hlog_mp hC_half hlog_z0_ge hlog_z0_hi hlog_z_lo hlog_z_hi
  have hW_ge_mu : μ ≤ W := Finset.sum_le_sum fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hP_all p hp).1.two_le
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hW_sub_mu : W - μ ≤ 8 / (z₀ : ℝ) := by
    have heq : W - μ = ∑ p ∈ P_all, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ)) := by
      dsimp [W, μ]; rw [Finset.sum_sub_distrib]
    rw [heq]; exact sum_primes_Ioc_inv_sub_one_sub_inv_le (by omega)
  have hW_ge1 : 1 ≤ W := by
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hα_gt1 : 1 < α :=
      calc (1 : ℝ) < α * Real.log 2 := hαl2
        _ ≤ α * 1 := mul_le_mul_of_nonneg_left hl2 hα_pos.le
        _ = α := mul_one α
    have hα_sub : 1 / 2 ≤ α - 2 * η := by linarith [hη_le_a, hα_gt1]
    have h1 : (1 : ℝ) ≤ (α - 2 * η) * Real.log (m : ℝ) :=
      calc (1 : ℝ) ≤ (1 / 2) * 100 := by norm_num
        _ ≤ (α - 2 * η) * Real.log (m : ℝ) := mul_le_mul hα_sub hlog_m_ge (by norm_num) (by linarith)
    linarith [hμ_bounds.1, hW_ge_mu, h1]
  have hW_le : W ≤ (α + 1) * Real.log (m : ℝ) := by
    have : 8 / (z₀ : ℝ) ≤ 1 := by rw [div_le_one (by exact_mod_cast (by omega : 0 < z₀))]; exact_mod_cast (by omega : 8 ≤ z₀)
    linarith [hμ_bounds.2, hW_sub_mu, this, hlog_m_ge, hη_pos]
  -- Bounds on `k₀, k₁`
  have hk0_ge1_and_nonneg : 1 ≤ k₀ ∧ 0 ≤ (α - 3 * η) * Real.log (m : ℝ) := by
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hα_gt1 : 1 < α :=
      calc (1 : ℝ) < α * Real.log 2 := hαl2
        _ ≤ α * 1 := mul_le_mul_of_nonneg_left hl2 hα_pos.le
        _ = α := mul_one α
    have h1 : (1 : ℝ) ≤ (α - 3 * η) * Real.log (m : ℝ) :=
      calc (1 : ℝ) ≤ (1 / 2) * 100 := by norm_num
        _ ≤ (α - 3 * η) * Real.log (m : ℝ) :=
            mul_le_mul (by linarith [hη_le_a, hα_gt1]) hlog_m_ge (by norm_num) (by linarith [hη_le_a, hα_gt1])
    exact ⟨by exact_mod_cast h1.trans (Nat.le_ceil _), by linarith⟩
  have hk0_ge1 : 1 ≤ k₀ := hk0_ge1_and_nonneg.1
  have hk0_le_k1 : k₀ ≤ k₁ := by
    have h1 : (k₀ : ℝ) ≤ (α - 3 * η) * Real.log (m : ℝ) + 1 :=
      (Nat.ceil_lt_add_one hk0_ge1_and_nonneg.2).le
    have h2 : 2 * α * Real.log (m : ℝ) - 1 < (k₁ : ℝ) := by linarith [Nat.lt_floor_add_one (2 * α * Real.log (m : ℝ))]
    have h3 : 10 ≤ η * Real.log (m : ℝ) := by
      have := (div_le_iff₀ hη_pos).mp
        (((le_max_left _ _).trans (le_max_right _ _)).trans hlog_big)
      linarith
    have hgap : (k₀ : ℝ) ≤ (k₁ : ℝ) := by
      have hpos_m : 0 ≤ (α + 3 * η) * Real.log (m : ℝ) := by positivity
      linarith [h1, h2, h3, hpos_m]
    exact_mod_cast hgap
  have hk1_le : (k₁ : ℝ) ≤ 2 * α * Real.log (m : ℝ) := Nat.floor_le (by positivity)
  have hzk1_lt : ((z : ℝ) ^ k₁) < Real.exp ((m : ℝ) ^ α) := by
    have hz_le : (z : ℝ) ≤ Real.exp ((m : ℝ) ^ α / (2 * α * Real.log (m : ℝ) + 1)) :=
      Nat.floor_le (Real.exp_pos _).le
    calc (z : ℝ) ^ k₁
        ≤ (Real.exp ((m : ℝ) ^ α / (2 * α * Real.log (m : ℝ) + 1))) ^ k₁ :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hz_le k₁
      _ = Real.exp ((k₁ : ℝ) * ((m : ℝ) ^ α / (2 * α * Real.log (m : ℝ) + 1))) := by
          rw [← Real.exp_nat_mul]
      _ < Real.exp ((m : ℝ) ^ α) := by
          refine Real.exp_lt_exp.mpr ?_
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          have hma_pos : 0 < (m : ℝ) ^ α := Real.rpow_pos_of_pos hm_pos α
          calc (k₁ : ℝ) * (m : ℝ) ^ α
              ≤ (2 * α * Real.log (m : ℝ)) * (m : ℝ) ^ α := mul_le_mul_of_nonneg_right hk1_le hma_pos.le
            _ < (2 * α * Real.log (m : ℝ) + 1) * (m : ℝ) ^ α := by linarith [hma_pos]
            _ = (m : ℝ) ^ α * (2 * α * Real.log (m : ℝ) + 1) := mul_comm _ _
  let f : Finset ℕ → ℝ := fun P ↦ ((P.powerset.filter (fun S ↦ S.Nonempty ∧ (∏ p ∈ S, p) % m = 1 % m)).card : ℝ)
  have h10_log : 10 ≤ η * Real.log (m : ℝ) := by
    have := (div_le_iff₀ hη_pos).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hlog_big); linarith
  have hz_pos_nat : 0 < z := by omega
  have hP_le_z : ∀ p ∈ P_all, p ≤ z := fun p hp ↦ (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  have hq_tail : 1 - deltaVal m α ≤ 4 * α / (η ^ 2 * Real.log (m : ℝ)) +
      ∑ k ∈ Finset.Icc k₀ k₁, ∑ P ∈ (P_all.powersetCard k).filter (fun P ↦ f P = 0), primeProb P_all P :=
    part_ii_Q_and_tail hm10 hα_pos hη_pos hz_pos_nat hlog_m_ge h10_log hP_all hP_le_z rfl hμ_bounds rfl rfl hk0_ge1_and_nonneg.2 hzk1_lt
  -- Uniform slice bound via `slice_zero_prob_le`!
  set err_sw := C_err / (m : ℝ) ^ (4 * α + 6)
  have hAP_all := part_ii_AP_all (w := w) (W := W) hm10 hα_pos hη_pos hηA hA_pos hC_sw_pos rfl rfl
    hmη_ge hmη_big hz0_ge3 hz0_le_z hz0_ge_half hlog_z0_ge hsq_z0 rfl hP_all rfl rfl hSW
  -- Finish bounding `∑_{k ∈ Icc k₀ k₁} P(|P| = k ∧ f P = 0) ≤ B_slice`
  set δ_w : ℝ := 4 * Real.exp (-(m : ℝ) ^ η)
  have hw_le_d : ∀ p ∈ P_all, w p ≤ δ_w := fun p hp ↦ by
    have hgt : (z₀ : ℝ) < (p : ℝ) := Nat.cast_lt.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hp_sub : (z₀ : ℝ) / 2 ≤ (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast (by omega : 2 ≤ z₀)
      linarith
    have h1 : Real.exp ((m : ℝ) ^ η) / 4 ≤ (p : ℝ) - 1 := by linarith [hz0_ge_half, hp_sub]
    dsimp [w, δ_w]; rw [Real.exp_neg, show 4 * (Real.exp ((m : ℝ) ^ η))⁻¹ = 4 / Real.exp ((m : ℝ) ^ η) by ring,
      div_le_div_iff₀ (by linarith [Real.exp_pos ((m : ℝ) ^ η)]) (Real.exp_pos _)]
    linarith
  set ε₀ : ℝ := 100 * (α + 1) ^ 2 * (Real.log (m : ℝ)) ^ 2 * Real.exp (-(m : ℝ) ^ η)
  have hε0_pos : 0 < ε₀ := by positivity
  have hS2_le : ∑ p ∈ P_all, (w p) ^ 2 ≤ 32 * Real.exp (-(m : ℝ) ^ η) := by
    have h1 : ∑ p ∈ P_all, (w p) ^ 2 ≤ 4 * ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hP_all p hp).1.two_le
      dsimp [w]; rw [one_div_pow, show 4 * ((1 : ℝ) / (p : ℝ) ^ 2) = 4 / (p : ℝ) ^ 2 by ring,
        show (1 : ℝ) / ((p : ℝ) - 1) ^ 2 = 4 / (4 * ((p : ℝ) - 1) ^ 2) by
          have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hp1_ne]]
      have hsq_le : (p : ℝ) ^ 2 ≤ 4 * ((p : ℝ) - 1) ^ 2 :=
        calc (p : ℝ) ^ 2 ≤ (2 * ((p : ℝ) - 1)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          _ = 4 * ((p : ℝ) - 1) ^ 2 := by ring
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq_le
    have h2 : ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 4 / (z₀ : ℝ) := sum_primes_Ioc_inv_sq_le (by omega)
    have h3 : 16 / (z₀ : ℝ) ≤ 32 * Real.exp (-(m : ℝ) ^ η) := by
      rw [Real.exp_neg, show 32 * (Real.exp ((m : ℝ) ^ η))⁻¹ = 32 / Real.exp ((m : ℝ) ^ η) by ring,
        div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < z₀)) (Real.exp_pos _)]
      linarith [hz0_ge_half]
    calc ∑ p ∈ P_all, (w p) ^ 2
        ≤ 4 * ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) ^ 2 := h1
      _ ≤ 4 * (4 / (z₀ : ℝ)) := by linarith [h2]
      _ = 16 / (z₀ : ℝ) := by ring
      _ ≤ 32 * Real.exp (-(m : ℝ) ^ η) := h3
  set B_sl : ℝ := 16 / (m : ℝ) ^ (δ₀ / 2) + 40 * ε₀ + 100 * (C_err + 1) / (m : ℝ) ^ 2
  have hB_sl_nn : 0 ≤ B_sl := by positivity
  have hk0_ge2 : 2 ≤ k₀ := by
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hα_gt1 : 1 < α := calc (1 : ℝ) < α * Real.log 2 := hαl2
      _ ≤ α * 1 := mul_le_mul_of_nonneg_left hl2 hα_pos.le
      _ = α := mul_one α
    have h2 : (2 : ℝ) ≤ (α - 3 * η) * Real.log (m : ℝ) := calc (2 : ℝ) ≤ (1 / 2) * 100 := by norm_num
      _ ≤ (α - 3 * η) * Real.log (m : ℝ) := mul_le_mul (by linarith [hη_le_a, hα_gt1]) hlog_m_ge (by norm_num) (by linarith [hη_le_a, hα_gt1])
    exact_mod_cast h2.trans (Nat.le_ceil _)
  have hslice_all := part_ii_slice_all (w := w) (W := W) (f := f) hm10 hα_pos hη_pos hδ₀_pos hC_err_pos hη_le_a hexp_gap
    hlog_m_ge herr_s hexp_k1 hε_s hε0_pos rfl rfl rfl rfl hP_all rfl rfl rfl
    hμ_bounds hW_ge_mu hW_ge1 hk0_ge2 (Nat.le_ceil _) hk1_le hw_le_d hS2_le hAP_all
  -- Sum over `k ∈ Icc k₀ k₁`
  have hsum_slices := sum_slices_le_of_each hB_sl_nn hP_all hslice_all
  have h1 : 1 - deltaVal m α ≤ 4 * α / (η ^ 2 * Real.log (m : ℝ)) + B_sl :=
    hq_tail.trans (add_le_add le_rfl hsum_slices)
  have hB_eq : 4 * α / (η ^ 2 * Real.log (m : ℝ)) + B_sl = B_tot m := by
    change _ = _ + _ + _ + _; dsimp [B_sl, ε₀]; ring
  linarith [h1, hB_eq]

end JSP000568
