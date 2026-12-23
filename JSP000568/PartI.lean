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
# Part I of Erdős Problem #697 (`α < 1 / log 2 → δ(m, α) → 0`)

Clean-room Lean 4 proof following Hall (1992) `[Ha92]`, *J. Number Theory* 42(3), 313–319:
- For `α < 1`, immediate from `delta_lt_proof`.
- For `1 ≤ α < 1 / log 2`, decompose `n ∈ targetSet m α` into four negligible bad sets
  (`d ≤ exp(m^(1/2))`, non-squarefree `(z, y]`-part, large `z`-smooth part `s_z(n) > exp((log m)^2)`,
  and `ω_{(z, y]}(n) > (1 + ε) α log m`) plus a good set bounded by factoring out `P⁺(d)` and
  applying Siegel–Walfisz (`exists_sum_primes_Ioc_mod_inv_sub_one_approx` with `A = 5`).
-/

@[expose] public section

open Filter Set Real Finset
open scoped Topology

namespace JSP000568

/-! ### Helper lemmas for Part I -/

/-- Periodic density subadditivity for `deltaVal m α`. -/
private lemma deltaVal_le_sum_five_periodic {m : ℕ} {α : ℝ}
    {L₁ L₂ L₃ L₄ L₅ : ℕ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hL₃ : 0 < L₃)
    (hL₄ : 0 < L₄) (hL₅ : 0 < L₅)
    {Q₁ Q₂ Q₃ Q₄ Q₅ : ℕ → Prop}
    [DecidablePred Q₁] [DecidablePred Q₂] [DecidablePred Q₃] [DecidablePred Q₄] [DecidablePred Q₅]
    (hp₁ : ∀ n, Q₁ (n + L₁) ↔ Q₁ n) (hp₂ : ∀ n, Q₂ (n + L₂) ↔ Q₂ n)
    (hp₃ : ∀ n, Q₃ (n + L₃) ↔ Q₃ n) (hp₄ : ∀ n, Q₄ (n + L₄) ↔ Q₄ n)
    (hp₅ : ∀ n, Q₅ (n + L₅) ↔ Q₅ n)
    (hcover : ∀ n, n ∈ targetSet m α → Q₁ n ∨ Q₂ n ∨ Q₃ n ∨ Q₄ n ∨ Q₅ n) :
    deltaVal m α ≤
      (((Finset.range L₁).filter Q₁).card : ℝ) / (L₁ : ℝ) +
      (((Finset.range L₂).filter Q₂).card : ℝ) / (L₂ : ℝ) +
      (((Finset.range L₃).filter Q₃).card : ℝ) / (L₃ : ℝ) +
      (((Finset.range L₄).filter Q₄).card : ℝ) / (L₄ : ℝ) +
      (((Finset.range L₅).filter Q₅).card : ℝ) / (L₅ : ℝ) := by
  classical
  have ht0 := tendsto_periodic_density (targetPeriod_pos m α) (P := fun n ↦ n ∈ targetSet m α)
    (targetSet_periodic_of_dvd fun _ hd ↦ dvd_targetPeriod hd)
  have ht1 := tendsto_periodic_density hL₁ hp₁
  have ht2 := tendsto_periodic_density hL₂ hp₂
  have ht3 := tendsto_periodic_density hL₃ hp₃
  have ht4 := tendsto_periodic_density hL₄ hp₄
  have ht5 := tendsto_periodic_density hL₅ hp₅
  have htsum := (((ht1.add ht2).add ht3).add ht4).add ht5
  refine le_of_tendsto_of_tendsto ht0 htsum (Eventually.of_forall fun b ↦ ?_)
  have hsub : (Finset.range b).filter (fun n ↦ n ∈ targetSet m α) ⊆
      (((Finset.range b).filter Q₁ ∪ (Finset.range b).filter Q₂) ∪
       (Finset.range b).filter Q₃ ∪ (Finset.range b).filter Q₄) ∪
      (Finset.range b).filter Q₅ := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hb, hmem⟩
    rcases hcover n hmem with h1 | h2 | h3 | h4 | h5
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, h1⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, h2⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, h3⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, h4⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, h5⟩)
  have hcard : ((Finset.range b).filter (fun n ↦ n ∈ targetSet m α)).card ≤
      ((Finset.range b).filter Q₁).card + ((Finset.range b).filter Q₂).card +
      ((Finset.range b).filter Q₃).card + ((Finset.range b).filter Q₄).card +
      ((Finset.range b).filter Q₅).card := by
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
            (Finset.card_union_le _ _) _)) _)) _)
  have hcast : (((Finset.range b).filter (fun n ↦ n ∈ targetSet m α)).card : ℝ) ≤
      (((Finset.range b).filter Q₁).card : ℝ) + (((Finset.range b).filter Q₂).card : ℝ) +
      (((Finset.range b).filter Q₃).card : ℝ) + (((Finset.range b).filter Q₄).card : ℝ) +
      (((Finset.range b).filter Q₅).card : ℝ) := by exact_mod_cast hcard
  have hdiv := div_le_div_of_nonneg_right hcast (Nat.cast_nonneg b)
  simpa only [add_div] using hdiv

/-- Exact CRT density of `{n : s ∣ n ∧ ∀ q ∈ S, q ∣ n ↔ q ∈ V}` modulo `M * ∏ q ∈ S, q`
when `s ∣ M`, `S` consists of primes, and `M.Coprime (∏ q ∈ S, q)`. -/
private lemma card_dvd_and_primeEvent_div {M s : ℕ} {S V : Finset ℕ}
    (hs : 0 < s) (hsM : s ∣ M) (hM : 0 < M) (hS : ∀ q ∈ S, q.Prime) (hVS : V ⊆ S)
    (hcop : M.Coprime (∏ q ∈ S, q)) :
    (((Finset.range (M * ∏ q ∈ S, q)).filter
        (fun n ↦ s ∣ n ∧ ∀ q ∈ S, q ∣ n ↔ q ∈ V)).card : ℝ) /
      ((M * ∏ q ∈ S, q : ℕ) : ℝ) = (1 / (s : ℝ)) * primeProb S V := by
  set P := ∏ q ∈ S, q
  have hP_pos : 0 < P := Finset.prod_pos fun q hq ↦ (hS q hq).pos
  let A := (Finset.range M).filter (fun a ↦ s ∣ a)
  let B := (Finset.range P).filter (fun b ↦ ∀ q ∈ S, q ∣ b ↔ q ∈ V)
  have hcard : ((Finset.range (M * P)).filter (fun n ↦ s ∣ n ∧ ∀ q ∈ S, q ∣ n ↔ q ∈ V)).card =
      A.card * B.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun n _ ↦ (n % M, n % P)) ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨_, hsn, hV⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt n hM), (Nat.dvd_mod_iff hsM).mpr hsn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hP_pos), fun q hq ↦ by
          dsimp only
          rw [Nat.dvd_mod_iff (Finset.dvd_prod_of_mem (fun x ↦ x) hq)]; exact hV q hq⟩⟩
    · intro n₁ h₁ n₂ h₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
      have hm : n₁ ≡ n₂ [MOD M * P] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      change n₁ % (M * P) = n₂ % (M * P) at hm
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
    · rintro ⟨a, b⟩ hab
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      let crt := Nat.chineseRemainder hcop a b
      have hlt : crt.val < M * P :=
        Nat.chineseRemainder_lt_mul hcop a b hM.ne' hP_pos.ne'
      have hmod_a : crt.val % M = a := by
        have := crt.property.1; change crt.val % M = a % M at this
        rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)] at this
      have hmod_b : crt.val % P = b := by
        have := crt.property.2; change crt.val % P = b % P at this
        rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)] at this
      refine ⟨crt.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_, fun q hq ↦ ?_⟩,
        Prod.ext hmod_a hmod_b⟩
      · rw [← Nat.dvd_mod_iff hsM, hmod_a]; exact (Finset.mem_filter.mp ha).2
      · rw [← Nat.dvd_mod_iff (Finset.dvd_prod_of_mem (fun x ↦ x) hq), hmod_b]
        exact (Finset.mem_filter.mp hb).2 q hq
  rw [hcard, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
  congr 1
  · rw [card_range_filter_dvd hs hsM]
    have hmul : ((M / s : ℕ) : ℝ) * (s : ℝ) = (M : ℝ) := by exact_mod_cast Nat.div_mul_cancel hsM
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    field_simp [hs_pos.ne', hM_pos.ne']; linarith
  · exact card_primeEvent_div_eq_primeProb hS hVS

/-- Sum of `1 / s` over divisors `s ∣ ∏ p ∈ T, p^K` is at most `∏ p ∈ T, p / (p - 1)`. -/
private lemma sum_dvd_prod_pow_inv_le {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (K : ℕ) :
    ∑ s ∈ (∏ p ∈ T, p ^ K).divisors, (1 : ℝ) / (s : ℝ) ≤
      ∏ p ∈ T, ((p : ℝ) / ((p : ℝ) - 1)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p R hp ih =>
    have hp_pr : p.Prime := hT p (Finset.mem_insert_self p R)
    have hR_pr : ∀ q ∈ R, q.Prime := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    have hdiv_prod : (p ^ K * ∏ q ∈ R, q ^ K).divisors =
        ((p ^ K).divisors ×ˢ (∏ q ∈ R, q ^ K).divisors).image (fun x ↦ x.1 * x.2) := by
      ext s; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨hdvd, _⟩
        obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
        have hpa : p ^ K ≠ 0 := pow_ne_zero K hp_pr.ne_zero
        have hRb : ∏ q ∈ R, q ^ K ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero K (hR_pr q hq).ne_zero
        exact ⟨(a, b), ⟨⟨ha, hpa⟩, ⟨hb, hRb⟩⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, hpa⟩, ⟨hb, hRb⟩⟩, rfl⟩
        exact ⟨mul_dvd_mul ha hb, mul_ne_zero hpa hRb⟩
    rw [Finset.prod_insert hp, Finset.prod_insert hp, hdiv_prod]
    calc ∑ s ∈ ((p ^ K).divisors ×ˢ (∏ q ∈ R, q ^ K).divisors).image (fun x : ℕ × ℕ ↦ x.1 * x.2),
            (1 : ℝ) / (s : ℝ)
        ≤ ∑ x ∈ (p ^ K).divisors ×ˢ (∏ q ∈ R, q ^ K).divisors, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg (f := fun s : ℕ ↦ (1 : ℝ) / (s : ℝ)) fun _ _ ↦ by positivity
      _ = (∑ a ∈ (p ^ K).divisors, (1 : ℝ) / (a : ℝ)) *
            (∑ b ∈ (∏ q ∈ R, q ^ K).divisors, (1 : ℝ) / (b : ℝ)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Nat.cast_mul]; ring
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * ∏ q ∈ R, ((q : ℝ) / ((q : ℝ) - 1)) := by
          refine mul_le_mul ?_ (ih hR_pr)
            (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_
          · rw [Nat.divisors_prime_pow hp_pr, Finset.sum_map]
            simp only [Function.Embedding.coeFn_mk]
            have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp_pr.two_le
            have hinv_lt : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            have heq : ∑ e ∈ Finset.range (K + 1), (1 : ℝ) / ((p ^ e : ℕ) : ℝ) =
                ∑ e ∈ Finset.range (K + 1), ((1 : ℝ) / (p : ℝ)) ^ e :=
              Finset.sum_congr rfl fun e _ ↦ by rw [Nat.cast_pow, one_div_pow]
            rw [heq, geom_sum_eq hinv_lt.ne]
            have hpow_nn : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (K + 1) := by positivity
            have hden : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
            calc (((1 : ℝ) / (p : ℝ)) ^ (K + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1)
                = (1 - ((1 : ℝ) / (p : ℝ)) ^ (K + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
                    rw [show ((1 : ℝ) / (p : ℝ)) ^ (K + 1) - 1 = -(1 - ((1 : ℝ) / (p : ℝ)) ^ (K + 1)) by ring,
                      show (1 : ℝ) / (p : ℝ) - 1 = -(1 - (1 : ℝ) / (p : ℝ)) by ring, neg_div_neg_eq]
              _ ≤ 1 / (1 - (1 : ℝ) / (p : ℝ)) := div_le_div_of_nonneg_right (by linarith) hden.le
              _ = (p : ℝ) / ((p : ℝ) - 1) := by
                  have h0 : (p : ℝ) ≠ 0 := by linarith
                  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
                  field_simp [h0, h1]
          · have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp_pr.two_le
            exact div_nonneg (by linarith) (by linarith)

open Classical in
/-- Markov bound on the `z`-smooth tail event modulo `M_z = ∏_{p ≤ z} p^K`. -/
private lemma smooth_tail_density_le {z K : ℕ} {S : ℝ} (hS : 1 < S) :
    let Mz := ∏ p ∈ Nat.primesLE z, p ^ K
    (((Finset.range Mz).filter (fun n ↦ ∃ s, s ∣ Mz ∧ S < (s : ℝ) ∧ s ∣ n)).card : ℝ) /
      (Mz : ℝ) ≤ (∑ p ∈ Nat.primesLE z, Real.log (p : ℝ) / ((p : ℝ) - 1)) / Real.log S := by
  intro Mz
  have hMz_pos : 0 < Mz := Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primesLE hp).pos K
  have hMz_r : (0 : ℝ) < Mz := Nat.cast_pos.mpr hMz_pos
  have hlogS_pos : 0 < Real.log S := Real.log_pos hS
  let g (n : ℕ) : ℝ :=
    ∑ p ∈ Nat.primesLE z, (∑ e ∈ Finset.Icc 1 K, if p ^ e ∣ n then (1 : ℝ) else 0) * Real.log (p : ℝ)
  have hg_nn : ∀ n, 0 ≤ g n := fun n ↦ Finset.sum_nonneg fun p hp ↦
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le))
  have hmarkov : ∀ n, (∃ s, s ∣ Mz ∧ S < (s : ℝ) ∧ s ∣ n) → Real.log S ≤ g n := by
    rintro n ⟨s, hsM, hSs, hsn⟩
    have hs_pos : 0 < s := Nat.cast_pos.mp (lt_trans (by linarith : (0 : ℝ) < 1) (lt_trans hS hSs))
    have hlog_s : Real.log S ≤ Real.log (s : ℝ) := Real.log_le_log (by linarith) hSs.le
    have hs_eq : Real.log (s : ℝ) = ∑ p ∈ Nat.primesLE z, (s.factorization p : ℝ) * Real.log (p : ℝ) := by
      have hfac : ∏ p ∈ s.primeFactors, p ^ s.factorization p = s :=
        (Nat.prod_primeFactors_pow_factorization hs_pos.ne').symm
      have hpdvd : ∀ (t : Finset ℕ) (p : ℕ), p.Prime → p ∣ ∏ q ∈ t, q ^ K → ∃ q ∈ t, p ∣ q ^ K := by
        intro t p hpr
        induction t using Finset.induction_on with
        | empty =>
          intro h; exfalso; exact hpr.not_dvd_one (by simpa using h)
        | @insert a r ha ih =>
          rw [Finset.prod_insert ha]
          intro h
          rcases hpr.dvd_mul.mp h with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a r, h1⟩
          · obtain ⟨q, hq, hqd⟩ := ih h2
            exact ⟨q, Finset.mem_insert_of_mem hq, hqd⟩
      have hsub : s.primeFactors ⊆ Nat.primesLE z := fun p hp ↦ by
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpM : p ∣ Mz := (Nat.dvd_of_mem_primeFactors hp).trans hsM
        obtain ⟨q, hq, hpq⟩ := hpdvd (Nat.primesLE z) p hpr hpM
        have hq_pr := Nat.prime_of_mem_primesLE hq
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hq_pr).mp (hpr.dvd_of_dvd_pow hpq)
        exact heq ▸ hq
      calc Real.log (s : ℝ)
          = Real.log ((∏ p ∈ s.primeFactors, p ^ s.factorization p : ℕ) : ℝ) := by
              rw [hfac]
        _ = ∑ p ∈ s.primeFactors, (s.factorization p : ℝ) * Real.log (p : ℝ) := by
              rw [Nat.cast_prod, Real.log_prod fun p hp ↦ by
                exact_mod_cast (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne']
              exact Finset.sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.log_pow]
        _ = ∑ p ∈ Nat.primesLE z, (s.factorization p : ℝ) * Real.log (p : ℝ) := by
              refine Finset.sum_subset hsub fun p _ hnp ↦ ?_
              have : s.factorization p = 0 := by
                rw [Nat.factorization_eq_zero_iff]
                by_cases hpr : p.Prime
                · exact Or.inr (Or.inl fun hd ↦ hnp (Nat.mem_primeFactors.mpr ⟨hpr, hd, hs_pos.ne'⟩))
                · exact Or.inl hpr
              simp [this]
    have hle_g : ∑ p ∈ Nat.primesLE z, (s.factorization p : ℝ) * Real.log (p : ℝ) ≤ g n := by
      refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right ?_
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le))
      have hpr := Nat.prime_of_mem_primesLE hp
      have hf_le_K : s.factorization p ≤ K := by
        have hfac_M : Mz.factorization p = K := by
          rw [Nat.factorization_prod fun q hq ↦ pow_ne_zero K (Nat.prime_of_mem_primesLE hq).ne_zero]
          simp only [Finset.sum_apply']
          rw [Finset.sum_eq_single p]
          · rw [Nat.factorization_pow]; simp [Nat.Prime.factorization_self hpr]
          · intro q hq hne
            rw [Nat.factorization_pow, Finsupp.smul_apply,
              (Nat.prime_of_mem_primesLE hq).factorization]
            simp [Finsupp.single_eq_of_ne hne.symm]
          · intro h; exact absurd hp h
        rw [← hfac_M]
        exact (Nat.factorization_le_iff_dvd hs_pos.ne' hMz_pos.ne').mpr hsM p
      calc (s.factorization p : ℝ)
          = ∑ _e ∈ Finset.Icc 1 (s.factorization p), (1 : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc]; simp
        _ = ∑ e ∈ Finset.Icc 1 (s.factorization p), (if p ^ e ∣ n then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun e he ↦ by
                have hed : p ^ e ∣ s := (Nat.pow_dvd_pow p (Finset.mem_Icc.mp he).2).trans
                  (Nat.ordProj_dvd s p)
                simp [hed.trans hsn]
        _ ≤ ∑ e ∈ Finset.Icc 1 K, (if p ^ e ∣ n then (1 : ℝ) else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hf_le_K)
                fun _ _ _ ↦ by split_ifs <;> norm_num
    linarith [hlog_s, hs_eq, hle_g]
  have hsum_g : ∑ n ∈ Finset.range Mz, g n ≤
      (Mz : ℝ) * ∑ p ∈ Nat.primesLE z, Real.log (p : ℝ) / ((p : ℝ) - 1) := by
    calc ∑ n ∈ Finset.range Mz, g n
        = ∑ p ∈ Nat.primesLE z, (∑ e ∈ Finset.Icc 1 K,
            (((Finset.range Mz).filter (fun n ↦ p ^ e ∣ n)).card : ℝ)) * Real.log (p : ℝ) := by
          dsimp [g]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.sum_mul, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ p ∈ Nat.primesLE z, (∑ e ∈ Finset.Icc 1 K, (Mz : ℝ) / ((p : ℝ) ^ e)) * Real.log (p : ℝ) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          congr 1; refine Finset.sum_congr rfl fun e he ↦ ?_
          have hpr := Nat.prime_of_mem_primesLE hp
          have hdvd : p ^ e ∣ Mz := (Nat.pow_dvd_pow p (Finset.mem_Icc.mp he).2).trans
            (Finset.dvd_prod_of_mem (fun q ↦ q ^ K) hp)
          rw [card_range_filter_dvd (pow_pos hpr.pos e) hdvd]
          have hmul : ((Mz / p ^ e : ℕ) : ℝ) * ((p ^ e : ℕ) : ℝ) = (Mz : ℝ) := by
            exact_mod_cast Nat.div_mul_cancel hdvd
          have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.mpr hpr.pos) e
          rw [Nat.cast_pow] at hmul
          field_simp [hpe_pos.ne']; linarith
      _ = (Mz : ℝ) * ∑ p ∈ Nat.primesLE z, (∑ e ∈ Finset.Icc 1 K, ((1 : ℝ) / (p : ℝ)) ^ e) *
            Real.log (p : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun e _ ↦ by rw [one_div_pow]; ring
      _ ≤ (Mz : ℝ) * ∑ p ∈ Nat.primesLE z, Real.log (p : ℝ) / ((p : ℝ) - 1) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ ?_) hMz_r.le
          have hp_pr := Nat.prime_of_mem_primesLE hp
          have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp_pr.two_le
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
          have hgeom : ∑ e ∈ Finset.Icc 1 K, ((1 : ℝ) / (p : ℝ)) ^ e ≤ 1 / ((p : ℝ) - 1) := by
            have hbij : ∑ e ∈ Finset.Icc 1 K, ((1 : ℝ) / (p : ℝ)) ^ e =
                ((1 : ℝ) / (p : ℝ)) * ∑ j ∈ Finset.range K, ((1 : ℝ) / (p : ℝ)) ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun e _ ↦ e - 1) ?_ ?_ ?_ ?_
              · intro e he; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp he; omega)
              · intro e₁ h₁ e₂ h₂ heq
                have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega
              · intro j hj; exact ⟨j + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega), by omega⟩
              · intro e he
                rw [← pow_succ', show e - 1 + 1 = e by have := Finset.mem_Icc.mp he; omega]
            rw [hbij]
            have hlt : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            rw [geom_sum_eq hlt.ne]
            have hpow_nn : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ K := by positivity
            have hden : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
            calc ((1 : ℝ) / (p : ℝ)) * ((((1 : ℝ) / (p : ℝ)) ^ K - 1) / ((1 : ℝ) / (p : ℝ) - 1))
                = ((1 : ℝ) / (p : ℝ)) * ((1 - ((1 : ℝ) / (p : ℝ)) ^ K) / (1 - (1 : ℝ) / (p : ℝ))) := by
                    congr 1
                    rw [show ((1 : ℝ) / (p : ℝ)) ^ K - 1 = -(1 - ((1 : ℝ) / (p : ℝ)) ^ K) by ring,
                      show (1 : ℝ) / (p : ℝ) - 1 = -(1 - (1 : ℝ) / (p : ℝ)) by ring, neg_div_neg_eq]
              _ ≤ ((1 : ℝ) / (p : ℝ)) * (1 / (1 - (1 : ℝ) / (p : ℝ))) :=
                  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hden.le) (by positivity)
              _ = 1 / ((p : ℝ) - 1) := by
                  have h0 : (p : ℝ) ≠ 0 := by linarith
                  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
                  field_simp [h0, h1]
          calc (∑ e ∈ Finset.Icc 1 K, ((1 : ℝ) / (p : ℝ)) ^ e) * Real.log (p : ℝ)
              ≤ (1 / ((p : ℝ) - 1)) * Real.log (p : ℝ) :=
                mul_le_mul_of_nonneg_right hgeom hlog_nn
            _ = Real.log (p : ℝ) / ((p : ℝ) - 1) := by ring
  have hcnt : Real.log S * (((Finset.range Mz).filter
      (fun n ↦ ∃ s, s ∣ Mz ∧ S < (s : ℝ) ∧ s ∣ n)).card : ℝ) ≤ ∑ n ∈ Finset.range Mz, g n := by
    calc Real.log S * (((Finset.range Mz).filter
            (fun n ↦ ∃ s, s ∣ Mz ∧ S < (s : ℝ) ∧ s ∣ n)).card : ℝ)
        = ∑ _n ∈ (Finset.range Mz).filter (fun n ↦ ∃ s, s ∣ Mz ∧ S < (s : ℝ) ∧ s ∣ n), Real.log S := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ (Finset.range Mz).filter (fun n ↦ ∃ s, s ∣ Mz ∧ S < (s : ℝ) ∧ s ∣ n), g n :=
            Finset.sum_le_sum fun n hn ↦ hmarkov n (Finset.mem_filter.mp hn).2
      _ ≤ ∑ n ∈ Finset.range Mz, g n :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ ↦ hg_nn n
  have hmul := hcnt.trans hsum_g
  rw [div_le_div_iff₀ hMz_r hlogS_pos]
  nlinarith [hmul]

/-- Helper: `(∏_{q ∈ P} (1 - 1/q)) * exp(∑_{q ∈ P} 1/(q-1)) ≤ exp 1` when `∑_{q ∈ P} 1/q^2 ≤ 1/2`. -/
private lemma prod_one_sub_inv_mul_exp_sum_le {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    (hsq : ∑ q ∈ P, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / 2) :
    (∏ q ∈ P, (1 - (1 : ℝ) / (q : ℝ))) * Real.exp (∑ q ∈ P, (1 : ℝ) / ((q : ℝ) - 1)) ≤
      Real.exp 1 := by
  have h1 : ∏ q ∈ P, (1 - (1 : ℝ) / (q : ℝ)) ≤ Real.exp (-(∑ q ∈ P, (1 : ℝ) / (q : ℝ))) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    have hprod_ind : ∀ (s : Finset ℕ), (∀ q ∈ s, 2 ≤ q) →
        ∏ q ∈ s, (1 - (1 : ℝ) / (q : ℝ)) ≤ ∏ q ∈ s, Real.exp (-((1 : ℝ) / (q : ℝ))) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha2 : (2 : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (hs a (Finset.mem_insert_self a t))
        have hstep : 1 - (1 : ℝ) / (a : ℝ) ≤ Real.exp (-((1 : ℝ) / (a : ℝ))) := by
          linarith [Real.add_one_le_exp (-((1 : ℝ) / (a : ℝ)))]
        exact mul_le_mul hstep (ih fun q hq ↦ hs q (Finset.mem_insert_of_mem hq))
          (Finset.prod_nonneg fun q hq ↦ by
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (hs q (Finset.mem_insert_of_mem hq))
            linarith [(div_le_one (by linarith : (0 : ℝ) < q)).mpr (by linarith : (1 : ℝ) ≤ q)])
          (Real.exp_pos _).le
    exact hprod_ind P fun q hq ↦ (hP q hq).two_le
  have h2 : ∑ q ∈ P, ((1 : ℝ) / ((q : ℝ) - 1) - (1 : ℝ) / (q : ℝ)) ≤ 1 := by
    calc ∑ q ∈ P, ((1 : ℝ) / ((q : ℝ) - 1) - (1 : ℝ) / (q : ℝ))
        ≤ ∑ q ∈ P, 2 * ((1 : ℝ) / (q : ℝ) ^ 2) := Finset.sum_le_sum fun q hq ↦ by
          have hq2 : (2 : ℝ) ≤ q := Nat.cast_le.mpr (hP q hq).two_le
          have h0 : (q : ℝ) ≠ 0 := by linarith
          have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
          have heq : (1 : ℝ) / ((q : ℝ) - 1) - 1 / (q : ℝ) = 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
            field_simp [h0, h1]; ring
          rw [heq, show 2 * ((1 : ℝ) / (q : ℝ) ^ 2) = 2 / (q : ℝ) ^ 2 by ring,
            show (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) = 2 / (2 * ((q : ℝ) * ((q : ℝ) - 1))) by
              field_simp [h0, h1]]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      _ = 2 * ∑ q ∈ P, (1 : ℝ) / (q : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 1 := by linarith
  calc (∏ q ∈ P, (1 - (1 : ℝ) / (q : ℝ))) * Real.exp (∑ q ∈ P, (1 : ℝ) / ((q : ℝ) - 1))
      ≤ Real.exp (-(∑ q ∈ P, (1 : ℝ) / (q : ℝ))) * Real.exp (∑ q ∈ P, (1 : ℝ) / ((q : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (∑ q ∈ P, ((1 : ℝ) / ((q : ℝ) - 1) - (1 : ℝ) / (q : ℝ))) := by
        rw [← Real.exp_add, Finset.sum_sub_distrib]; ring_nf
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr h2

/-- Helper: `∑_{r=0}^{k-1} (W^r / r!) * ∑_{j=0}^{k-1-r} (W^j / j!) ≤ 2^k * exp W` for `W ≥ 0`. -/
private lemma double_exp_partial_sum_le {W : ℝ} (hW : 0 ≤ W) (k : ℕ) :
    ∑ r ∈ Finset.range k, (W ^ r / (r.factorial : ℝ)) *
      (∑ j ∈ Finset.range (k - r), W ^ j / (j.factorial : ℝ)) ≤ (2 : ℝ) ^ k * Real.exp W := by
  have hconv : ∑ r ∈ Finset.range k, (W ^ r / (r.factorial : ℝ)) *
        (∑ j ∈ Finset.range (k - r), W ^ j / (j.factorial : ℝ)) =
      ∑ t ∈ Finset.range k, (2 * W) ^ t / (t.factorial : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ (f := fun r ↦ (W ^ r / (r.factorial : ℝ)) *
          (∑ j ∈ Finset.range (k + 1 - r), W ^ j / (j.factorial : ℝ))) k,
        Finset.sum_range_succ (f := fun t ↦ (2 * W) ^ t / (t.factorial : ℝ)) k]
      have hsplit : ∑ r ∈ Finset.range k, (W ^ r / (r.factorial : ℝ)) *
            (∑ j ∈ Finset.range (k + 1 - r), W ^ j / (j.factorial : ℝ)) =
          (∑ r ∈ Finset.range k, (W ^ r / (r.factorial : ℝ)) *
            (∑ j ∈ Finset.range (k - r), W ^ j / (j.factorial : ℝ))) +
          ∑ r ∈ Finset.range k, (W ^ r / (r.factorial : ℝ)) *
            (W ^ (k - r) / ((k - r).factorial : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrk : r < k := Finset.mem_range.mp hr
        rw [show k + 1 - r = (k - r) + 1 by omega, Finset.sum_range_succ, mul_add]
      rw [hsplit, ih]
      simp only [show k + 1 - k = 1 by omega, Finset.sum_range_one, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, mul_one]
      have hlast : (∑ r ∈ Finset.range k, (W ^ r / (r.factorial : ℝ)) *
            (W ^ (k - r) / ((k - r).factorial : ℝ))) + W ^ k / (k.factorial : ℝ) =
          ∑ r ∈ Finset.range (k + 1), (W ^ r / (r.factorial : ℝ)) *
            (W ^ (k - r) / ((k - r).factorial : ℝ)) := by
        rw [Finset.sum_range_succ]; simp
      rw [add_assoc, hlast]
      congr 1
      have hbin := add_pow W W k
      rw [show W + W = 2 * W by ring] at hbin
      rw [hbin, Finset.sum_div]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrk : r ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      have hch := Nat.choose_mul_factorial_mul_factorial hrk
      have hch_r : (k.choose r : ℝ) * (r.factorial : ℝ) * ((k - r).factorial : ℝ) = (k.factorial : ℝ) := by
        exact_mod_cast hch
      have hfr : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfkr : ((k - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfr, hfk, hfkr]
      have hpow : W ^ r * W ^ (k - r) = W ^ k := by rw [← pow_add, show r + (k - r) = k by omega]
      rw [← hch_r]; ring
  rw [hconv]
  calc ∑ t ∈ Finset.range k, (2 * W) ^ t / (t.factorial : ℝ)
      ≤ ∑ t ∈ Finset.range k, (2 : ℝ) ^ k * (W ^ t / (t.factorial : ℝ)) :=
        Finset.sum_le_sum fun t ht ↦ by
          rw [mul_pow, show (2 : ℝ) ^ t * W ^ t / (t.factorial : ℝ) =
            (2 : ℝ) ^ t * (W ^ t / (t.factorial : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp ht).le) (by positivity)
    _ = (2 : ℝ) ^ k * ∑ t ∈ Finset.range k, W ^ t / (t.factorial : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ k * Real.exp W :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hW k) (by positivity)

/-- Key good-set density bound for Part I:
for `M = M_z * M_mid`, if `Qgood n` holds whenever `∃ s ∣ M_z, U' ⊆ P_mid (|U'| ≤ k-1),
p ∈ P_hi \ U'` with `s * ∏ U' * p ≡ 1 [MOD m]`, `s ∣ n`, `∏ U' ∣ n`, `p ∣ n`,
and `ω_{P_mid}(n) ≤ k`, then its density is at most
`exp 1 * (∑_{s ∣ M_z} 1/s) * B_ap * 2^k`. -/
private lemma good_set_density_le {m z K k : ℕ} {P_mid P_hi : Finset ℕ} {B_ap : ℝ}
    (hm : 1 ≤ m) (hB_nn : 0 ≤ B_ap) (hP_mid : ∀ q ∈ P_mid, q.Prime ∧ z < q)
    (hP_hi_sub : P_hi ⊆ P_mid)
    (hsq : ∑ q ∈ P_mid, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / 2)
    (hAP : ∀ r : ℕ, r.Coprime m →
      ∑ p ∈ P_hi.filter (fun p ↦ p % m = r % m), (1 : ℝ) / ((p : ℝ) - 1) ≤ B_ap) :
    let Mz := ∏ p ∈ Nat.primesLE z, p ^ K
    let Mmid := ∏ q ∈ P_mid, q
    let Qgood (n : ℕ) : Prop :=
      ∃ s ∈ Mz.divisors, ∃ U' ∈ P_mid.powerset, U'.card < k ∧
        ∃ p ∈ P_hi, p ∉ U' ∧ (s * (∏ q ∈ U', q) * p) % m = 1 % m ∧
        s ∣ n ∧ (∏ q ∈ U', q) ∣ n ∧ p ∣ n ∧ (P_mid.filter (· ∣ n)).card ≤ k
    open scoped Classical in
    (((Finset.range (Mz * Mmid)).filter Qgood).card : ℝ) / ((Mz * Mmid : ℕ) : ℝ) ≤
      Real.exp 1 * (∑ s ∈ Mz.divisors, (1 : ℝ) / (s : ℝ)) * B_ap * (2 : ℝ) ^ k := by
  classical
  intro Mz Mmid Qgood
  have hMz_pos : 0 < Mz := Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primesLE hp).pos K
  have hMmid_pos : 0 < Mmid := Finset.prod_pos fun q hq ↦ (hP_mid q hq).1.pos
  have hL_pos : 0 < Mz * Mmid := Nat.mul_pos hMz_pos hMmid_pos
  have hcop_MM : Mz.Coprime Mmid :=
    Nat.Coprime.prod_left fun p hp ↦ (Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp) (hP_mid q hq).1).mpr fun heq ↦ by
        have := (Nat.mem_primesLE.mp hp).1
        have := (hP_mid q hq).2; omega).pow_left K
  let w (q : ℕ) : ℝ := 1 / ((q : ℝ) - 1)
  have hw_nn : ∀ q ∈ P_mid, 0 ≤ w q := fun q hq ↦ by
    have hq2 : (2 : ℝ) ≤ q := Nat.cast_le.mpr (hP_mid q hq).1.two_le
    exact div_nonneg zero_le_one (by linarith)
  set W_tot := ∑ q ∈ P_mid, w q
  have hW_nn : 0 ≤ W_tot := Finset.sum_nonneg hw_nn
  let idx := (Mz.divisors ×ˢ (P_mid.powerset.filter (fun U' ↦ U'.card < k))).sigma fun x ↦
    P_hi.filter (fun p ↦ p ∉ x.2 ∧ (x.1 * (∏ q ∈ x.2, q) * p) % m = 1 % m)
  let E (s : ℕ) (U' : Finset ℕ) (p : ℕ) : Finset ℕ :=
    (Finset.range (Mz * Mmid)).filter (fun n ↦ s ∣ n ∧ (∏ q ∈ U', q) ∣ n ∧ p ∣ n ∧
      (P_mid.filter (· ∣ n)).card ≤ k)
  have hcover : (Finset.range (Mz * Mmid)).filter Qgood ⊆
      idx.biUnion fun t ↦ E t.1.1 t.1.2 t.2 := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnR, s, hs, U', hU', hUc, p, hp, hpU, hmod, hsn, hUn, hpn, hcard⟩
    exact Finset.mem_biUnion.mpr ⟨⟨(s, U'), p⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_product.mpr ⟨hs, Finset.mem_filter.mpr ⟨hU', hUc⟩⟩,
       Finset.mem_filter.mpr ⟨hp, hpU, hmod⟩⟩,
      Finset.mem_filter.mpr ⟨hnR, hsn, hUn, hpn, hcard⟩⟩
  -- For each `(s, U', p)`, bound `|E s U' p| / (Mz * Mmid)` via CRT + `elemSym_le_pow_div_factorial`.
  have hE_bound : ∀ s ∈ Mz.divisors, ∀ U' ∈ P_mid.powerset, U'.card < k →
      ∀ p ∈ P_hi, p ∉ U' →
      ((E s U' p).card : ℝ) / ((Mz * Mmid : ℕ) : ℝ) ≤
        (1 / (s : ℝ)) * (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) *
          (∏ q ∈ U', w q) * w p *
          ∑ j ∈ Finset.range (k - U'.card), W_tot ^ j / (j.factorial : ℝ) := by
    intro s hs U' hU' hUc p hp hpU
    have hs_pos : 0 < s := Nat.pos_of_mem_divisors hs
    have hsM : s ∣ Mz := Nat.dvd_of_mem_divisors hs
    have hU'_sub : U' ⊆ P_mid := Finset.mem_powerset.mp hU'
    have hp_mid : p ∈ P_mid := hP_hi_sub hp
    let Vset := (P_mid.powerset).filter (fun V ↦ insert p U' ⊆ V ∧ V.card ≤ k)
    have hE_sub : E s U' p ⊆ Vset.biUnion fun V ↦
        (Finset.range (Mz * Mmid)).filter (fun n ↦ s ∣ n ∧ ∀ q ∈ P_mid, q ∣ n ↔ q ∈ V) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnR, hsn, hUn, hpn, hcard⟩
      let V := P_mid.filter (· ∣ n)
      refine Finset.mem_biUnion.mpr ⟨V, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_, hcard⟩,
        Finset.mem_filter.mpr ⟨hnR, hsn, fun q hq ↦ by simp [V, hq]⟩⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqU
      · exact Finset.mem_filter.mpr ⟨hp_mid, hpn⟩
      · exact Finset.mem_filter.mpr ⟨hU'_sub hqU, (Finset.dvd_prod_of_mem id hqU).trans hUn⟩
    have hcard_le : ((E s U' p).card : ℝ) / ((Mz * Mmid : ℕ) : ℝ) ≤
        ∑ V ∈ Vset, (1 / (s : ℝ)) * primeProb P_mid V := by
      calc ((E s U' p).card : ℝ) / ((Mz * Mmid : ℕ) : ℝ)
          ≤ (∑ V ∈ Vset, (((Finset.range (Mz * Mmid)).filter
              (fun n ↦ s ∣ n ∧ ∀ q ∈ P_mid, q ∣ n ↔ q ∈ V)).card : ℝ)) /
              ((Mz * Mmid : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right
              (by exact_mod_cast (Finset.card_le_card hE_sub).trans Finset.card_biUnion_le)
              (Nat.cast_nonneg _)
        _ = ∑ V ∈ Vset, (((Finset.range (Mz * Mmid)).filter
              (fun n ↦ s ∣ n ∧ ∀ q ∈ P_mid, q ∣ n ↔ q ∈ V)).card : ℝ) /
              ((Mz * Mmid : ℕ) : ℝ) := Finset.sum_div _ _ _
        _ = ∑ V ∈ Vset, (1 / (s : ℝ)) * primeProb P_mid V :=
            Finset.sum_congr rfl fun V hV ↦
              card_dvd_and_primeEvent_div hs_pos hsM hMz_pos (fun q hq ↦ (hP_mid q hq).1)
                (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1) hcop_MM
    have hsum_V : ∑ V ∈ Vset, (1 / (s : ℝ)) * primeProb P_mid V =
        (1 / (s : ℝ)) * (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) *
          (∏ q ∈ U', w q) * w p *
          ∑ j ∈ Finset.range (k - U'.card), elemSym w (P_mid \ insert p U') j := by
      have hV_bij : ∑ V ∈ Vset, ∏ q ∈ V, w q =
          (∏ q ∈ U', w q) * w p *
            ∑ j ∈ Finset.range (k - U'.card), elemSym w (P_mid \ insert p U') j := by
        rw [Finset.mul_sum]
        have hpart : Vset = (Finset.range (k - U'.card)).biUnion fun j ↦
            ((P_mid \ insert p U').powersetCard j).image (fun W ↦ insert p U' ∪ W) := by
          ext V; simp only [Vset, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
            Finset.mem_range, Finset.mem_image, Finset.mem_powersetCard]
          constructor
          · rintro ⟨hVP, hsub, hVc⟩
            refine ⟨(V \ insert p U').card, ?_, V \ insert p U',
              ⟨Finset.sdiff_subset_sdiff hVP Finset.Subset.rfl, rfl⟩,
              Finset.union_sdiff_of_subset hsub⟩
            have hc1 : (insert p U').card = U'.card + 1 := Finset.card_insert_of_notMem hpU
            rw [Finset.card_sdiff_of_subset hsub, hc1]; omega
          · rintro ⟨j, hj, W, ⟨hWP, hWc⟩, rfl⟩
            have hdisj : Disjoint (insert p U') W := Finset.disjoint_left.mpr fun q h1 h2 ↦
              (Finset.mem_sdiff.mp (hWP h2)).2 h1
            refine ⟨Finset.union_subset (Finset.insert_subset hp_mid hU'_sub)
                (hWP.trans Finset.sdiff_subset), Finset.subset_union_left, ?_⟩
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hpU, hWc]; omega
        have hdisj_j : ((Finset.range (k - U'.card) : Set ℕ)).PairwiseDisjoint fun j ↦
            ((P_mid \ insert p U').powersetCard j).image (fun W ↦ insert p U' ∪ W) := by
          intro j₁ _ j₂ _ hne
          refine Finset.disjoint_left.mpr fun V h1 h2 ↦ hne ?_
          obtain ⟨W₁, hW₁, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨W₂, hW₂, heq⟩ := Finset.mem_image.mp h2
          have hd1 : Disjoint (insert p U') W₁ := Finset.disjoint_left.mpr fun q hq1 hq2 ↦
            (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hW₁).1 hq2)).2 hq1
          have hd2 : Disjoint (insert p U') W₂ := Finset.disjoint_left.mpr fun q hq1 hq2 ↦
            (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hW₂).1 hq2)).2 hq1
          have hsd : ∀ (W : Finset ℕ), Disjoint (insert p U') W → (insert p U' ∪ W) \ insert p U' = W :=
            fun W hd ↦ by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
              exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_left hn,
                fun hx ↦ ⟨Or.inr hx, Finset.disjoint_right.mp hd hx⟩⟩
          have : W₁ = W₂ := by
            have := congrArg (fun X ↦ X \ insert p U') heq.symm
            rwa [hsd W₁ hd1, hsd W₂ hd2] at this
          rw [← (Finset.mem_powersetCard.mp hW₁).2, ← (Finset.mem_powersetCard.mp hW₂).2, this]
        rw [hpart, Finset.sum_biUnion hdisj_j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_image (fun W₁ h₁ W₂ h₂ heq ↦ by
          have hd1 : Disjoint (insert p U') W₁ := Finset.disjoint_left.mpr fun q hq1 hq2 ↦
            (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp h₁).1 hq2)).2 hq1
          have hd2 : Disjoint (insert p U') W₂ := Finset.disjoint_left.mpr fun q hq1 hq2 ↦
            (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp h₂).1 hq2)).2 hq1
          have hsd : ∀ (W : Finset ℕ), Disjoint (insert p U') W → (insert p U' ∪ W) \ insert p U' = W :=
            fun W hd ↦ by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
              exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_left hn,
                fun hx ↦ ⟨Or.inr hx, Finset.disjoint_right.mp hd hx⟩⟩
          have := congrArg (fun X ↦ X \ insert p U') heq
          rwa [hsd W₁ hd1, hsd W₂ hd2] at this)]
        dsimp [elemSym]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun W hW ↦ ?_
        have hd : Disjoint (insert p U') W := Finset.disjoint_left.mpr fun q hq1 hq2 ↦
          (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hW).1 hq2)).2 hq1
        rw [Finset.prod_union hd, Finset.prod_insert hpU]; ring
      calc ∑ V ∈ Vset, (1 / (s : ℝ)) * primeProb P_mid V
          = (1 / (s : ℝ)) * (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) * ∑ V ∈ Vset, ∏ q ∈ V, w q := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun V _ ↦ ?_
            dsimp [primeProb, w]; ring
        _ = _ := by rw [hV_bij]; ring
    calc ((E s U' p).card : ℝ) / ((Mz * Mmid : ℕ) : ℝ)
        ≤ _ := hcard_le
      _ = _ := hsum_V
      _ ≤ (1 / (s : ℝ)) * (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) *
            (∏ q ∈ U', w q) * w p *
            ∑ j ∈ Finset.range (k - U'.card), W_tot ^ j / (j.factorial : ℝ) := by
          have hpref : 0 ≤ (1 / (s : ℝ)) * (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) *
              (∏ q ∈ U', w q) * w p := by
            refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ?_) ?_) (hw_nn p hp_mid)
            · exact Finset.prod_nonneg fun q hq ↦ by
                have hq2 : (2 : ℝ) ≤ q := Nat.cast_le.mpr (hP_mid q hq).1.two_le
                linarith [(div_le_one (by linarith : (0 : ℝ) < q)).mpr (by linarith : (1 : ℝ) ≤ q)]
            · exact Finset.prod_nonneg fun q hq ↦ hw_nn q (hU'_sub hq)
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            (elemSym_mono_subset Finset.sdiff_subset hw_nn j).trans
              (elemSym_le_pow_div_factorial hw_nn j)) hpref
  -- Sum over `idx`!
  have hsum_all : (((Finset.range (Mz * Mmid)).filter Qgood).card : ℝ) / ((Mz * Mmid : ℕ) : ℝ) ≤
      (∑ s ∈ Mz.divisors, (1 : ℝ) / (s : ℝ)) *
      (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) * B_ap *
      (∑ r ∈ Finset.range k, elemSym w P_mid r *
        ∑ j ∈ Finset.range (k - r), W_tot ^ j / (j.factorial : ℝ)) := by
    have hstep1 : (((Finset.range (Mz * Mmid)).filter Qgood).card : ℝ) / ((Mz * Mmid : ℕ) : ℝ) ≤
        ∑ s ∈ Mz.divisors, ∑ U' ∈ P_mid.powerset.filter (fun U' ↦ U'.card < k),
          ∑ p ∈ P_hi.filter (fun p ↦ p ∉ U' ∧ (s * (∏ q ∈ U', q) * p) % m = 1 % m),
            (1 / (s : ℝ)) * (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) *
              (∏ q ∈ U', w q) * w p *
              ∑ j ∈ Finset.range (k - U'.card), W_tot ^ j / (j.factorial : ℝ) := by
      calc _ ≤ (∑ t ∈ idx, ((E t.1.1 t.1.2 t.2).card : ℝ)) / ((Mz * Mmid : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right
                (by exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le)
                (Nat.cast_nonneg _)
        _ = ∑ t ∈ idx, ((E t.1.1 t.1.2 t.2).card : ℝ) / ((Mz * Mmid : ℕ) : ℝ) :=
              Finset.sum_div _ _ _
        _ ≤ ∑ t ∈ idx, (1 / (t.1.1 : ℝ)) * (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) *
              (∏ q ∈ t.1.2, w q) * w t.2 *
              ∑ j ∈ Finset.range (k - t.1.2.card), W_tot ^ j / (j.factorial : ℝ) := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              rcases Finset.mem_sigma.mp ht with ⟨h1, h2⟩
              rcases Finset.mem_product.mp h1 with ⟨hs, hU'⟩
              rcases Finset.mem_filter.mp hU' with ⟨hUp, hUc⟩
              rcases Finset.mem_filter.mp h2 with ⟨hp, hpU, _⟩
              exact hE_bound t.1.1 hs t.1.2 hUp hUc t.2 hp hpU
        _ = _ := by rw [Finset.sum_sigma, Finset.sum_product]
    have hprod_nn : 0 ≤ ∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ)) :=
      Finset.prod_nonneg fun q hq ↦ by
        have hq2 : (2 : ℝ) ≤ q := Nat.cast_le.mpr (hP_mid q hq).1.two_le
        linarith [(div_le_one (by linarith : (0 : ℝ) < q)).mpr (by linarith : (1 : ℝ) ≤ q)]
    have hstep2 : ∀ s ∈ Mz.divisors, ∀ U' ∈ P_mid.powerset.filter (fun U' ↦ U'.card < k),
        ∑ p ∈ P_hi.filter (fun p ↦ p ∉ U' ∧ (s * (∏ q ∈ U', q) * p) % m = 1 % m),
          (1 / (s : ℝ)) * (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) *
            (∏ q ∈ U', w q) * w p *
            ∑ j ∈ Finset.range (k - U'.card), W_tot ^ j / (j.factorial : ℝ) ≤
        (1 / (s : ℝ)) * (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) * B_ap *
          ((∏ q ∈ U', w q) * ∑ j ∈ Finset.range (k - U'.card), W_tot ^ j / (j.factorial : ℝ)) := by
      intro s _ U' hU'
      set d' := s * ∏ q ∈ U', q
      have hU'_nn : 0 ≤ ∏ q ∈ U', w q :=
        Finset.prod_nonneg fun q hq ↦ hw_nn q (Finset.mem_powerset.mp (Finset.mem_filter.mp hU').1 hq)
      have hfac_nn : 0 ≤ (1 / (s : ℝ)) * (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) *
          ((∏ q ∈ U', w q) * ∑ j ∈ Finset.range (k - U'.card), W_tot ^ j / (j.factorial : ℝ)) :=
        mul_nonneg (mul_nonneg (by positivity) hprod_nn)
          (mul_nonneg hU'_nn (Finset.sum_nonneg fun _ _ ↦ by positivity))
      rw [show (∑ p ∈ P_hi.filter (fun p ↦ p ∉ U' ∧ (d' * p) % m = 1 % m),
            (1 / (s : ℝ)) * (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) *
              (∏ q ∈ U', w q) * w p *
              ∑ j ∈ Finset.range (k - U'.card), W_tot ^ j / (j.factorial : ℝ)) =
          ((1 / (s : ℝ)) * (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) *
            ((∏ q ∈ U', w q) * ∑ j ∈ Finset.range (k - U'.card), W_tot ^ j / (j.factorial : ℝ))) *
          (∑ p ∈ P_hi.filter (fun p ↦ p ∉ U' ∧ (d' * p) % m = 1 % m), w p) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
      have hinner : ∑ p ∈ P_hi.filter (fun p ↦ p ∉ U' ∧ (d' * p) % m = 1 % m), w p ≤ B_ap := by
        by_cases hcop_d : d'.Coprime m
        · let hnm : NeZero m := ⟨by omega⟩
          let r : ℕ := ((d' : ZMod m)⁻¹).val
          have hr_unit : IsUnit (r : ZMod m) := by
            have hinv : (r : ZMod m) = (d' : ZMod m)⁻¹ := ZMod.natCast_zmod_val _
            rw [hinv]
            let u : (ZMod m)ˣ := ZMod.unitOfCoprime d' hcop_d
            refine ⟨u⁻¹, ?_⟩
            have hmul_inv : (d' : ZMod m) * (d' : ZMod m)⁻¹ = 1 :=
              ZMod.mul_inv_of_unit _ ⟨u, rfl⟩
            have hu_inv : ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (d' : ZMod m) = 1 := Units.inv_mul u
            calc ((u⁻¹ : (ZMod m)ˣ) : ZMod m)
                = ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * ((d' : ZMod m) * (d' : ZMod m)⁻¹) := by
                    rw [hmul_inv, mul_one]
              _ = (((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (d' : ZMod m)) * (d' : ZMod m)⁻¹ := by
                    rw [mul_assoc]
              _ = (d' : ZMod m)⁻¹ := by rw [hu_inv, one_mul]
          have hr_cop : r.Coprime m := (ZMod.isUnit_iff_coprime r m).mp hr_unit
          have hsub : P_hi.filter (fun p ↦ p ∉ U' ∧ (d' * p) % m = 1 % m) ⊆
              P_hi.filter (fun p ↦ p % m = r % m) := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hphi, _, hmod⟩
            refine Finset.mem_filter.mpr ⟨hphi, ?_⟩
            have h1 : (d' : ZMod m) * (p : ZMod m) = 1 := by
              rw [← Nat.cast_mul, ← Nat.cast_one]
              exact (ZMod.natCast_eq_natCast_iff' (d' * p) 1 m).mpr hmod
            have hd_unit : IsUnit (d' : ZMod m) := (ZMod.isUnit_iff_coprime d' m).mpr hcop_d
            have hp_eq : (p : ZMod m) = (r : ZMod m) := by
              rw [ZMod.natCast_zmod_val]
              have := congrArg (fun x : ZMod m ↦ (d' : ZMod m)⁻¹ * x) h1
              rw [← mul_assoc, ZMod.inv_mul_of_unit _ hd_unit, one_mul, mul_one] at this
              exact this
            exact (ZMod.natCast_eq_natCast_iff' p r m).mp hp_eq
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
            hw_nn p (hP_hi_sub (Finset.mem_filter.mp hp).1)).trans (hAP r hr_cop)
        · have hempty : P_hi.filter (fun p ↦ p ∉ U' ∧ (d' * p) % m = 1 % m) = ∅ := by
            refine Finset.filter_eq_empty_iff.mpr fun p _ ⟨_, hmod⟩ ↦ hcop_d ?_
            have hd1 : Nat.gcd (d' * p) m = 1 := by
              have hme : d' * p ≡ 1 [MOD m] := hmod
              rw [hme.gcd_eq]; simp
            exact Nat.coprime_iff_gcd_eq_one.mpr
              (Nat.eq_one_of_dvd_one (hd1 ▸ Nat.dvd_gcd
                ((Nat.gcd_dvd_left d' m).trans (dvd_mul_right d' p)) (Nat.gcd_dvd_right d' m)))
          rw [hempty, Finset.sum_empty]; exact hB_nn
      calc _ ≤ ((1 / (s : ℝ)) * (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) *
              ((∏ q ∈ U', w q) * ∑ j ∈ Finset.range (k - U'.card), W_tot ^ j / (j.factorial : ℝ))) *
              B_ap := mul_le_mul_of_nonneg_left hinner hfac_nn
        _ = _ := by ring
    have hU_group : ∑ U' ∈ P_mid.powerset.filter (fun U' ↦ U'.card < k),
        (∏ q ∈ U', w q) * ∑ j ∈ Finset.range (k - U'.card), W_tot ^ j / (j.factorial : ℝ) =
        ∑ r ∈ Finset.range k, elemSym w P_mid r *
          ∑ j ∈ Finset.range (k - r), W_tot ^ j / (j.factorial : ℝ) := by
      have hpart : P_mid.powerset.filter (fun U' ↦ U'.card < k) =
          (Finset.range k).biUnion fun r ↦ P_mid.powersetCard r := by
        ext U'; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hsub, hlt⟩; exact ⟨U'.card, hlt, hsub, rfl⟩
        · rintro ⟨r, hr, hsub, rfl⟩; exact ⟨hsub, hr⟩
      have hdisj : ((Finset.range k : Set ℕ)).PairwiseDisjoint fun r ↦ P_mid.powersetCard r :=
        fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun U h1 h2 ↦
          hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
      rw [hpart, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [elemSym]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun U' hU' ↦ by rw [(Finset.mem_powersetCard.mp hU').2]
    calc _ ≤ ∑ s ∈ Mz.divisors, ∑ U' ∈ P_mid.powerset.filter (fun U' ↦ U'.card < k),
              (1 / (s : ℝ)) * (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) * B_ap *
                ((∏ q ∈ U', w q) * ∑ j ∈ Finset.range (k - U'.card), W_tot ^ j / (j.factorial : ℝ)) :=
            hstep1.trans (Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun U' hU' ↦ hstep2 s hs U' hU')
      _ = _ := by
          rw [← hU_group]
          have h1 : (∑ s ∈ Mz.divisors, (1 : ℝ) / (s : ℝ)) *
                (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) * B_ap *
                ∑ U' ∈ P_mid.powerset.filter (fun U' ↦ U'.card < k),
                  (∏ q ∈ U', w q) * ∑ j ∈ Finset.range (k - U'.card), W_tot ^ j / (j.factorial : ℝ) =
              ∑ s ∈ Mz.divisors, ((1 : ℝ) / (s : ℝ)) *
                (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) * B_ap *
                ∑ U' ∈ P_mid.powerset.filter (fun U' ↦ U'.card < k),
                  (∏ q ∈ U', w q) * ∑ j ∈ Finset.range (k - U'.card), W_tot ^ j / (j.factorial : ℝ) := by
            simp only [Finset.sum_mul]
          rw [h1]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
  calc _ ≤ _ := hsum_all
    _ ≤ (∑ s ∈ Mz.divisors, (1 : ℝ) / (s : ℝ)) *
          (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) * B_ap *
          ((2 : ℝ) ^ k * Real.exp W_tot) := by
        have hpref_nn : 0 ≤ (∑ s ∈ Mz.divisors, (1 : ℝ) / (s : ℝ)) *
            (∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) * B_ap :=
          mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (Finset.prod_nonneg fun q hq ↦ by
              have hq2 : (2 : ℝ) ≤ q := Nat.cast_le.mpr (hP_mid q hq).1.two_le
              linarith [(div_le_one (by linarith : (0 : ℝ) < q)).mpr (by linarith : (1 : ℝ) ≤ q)]))
            hB_nn
        refine mul_le_mul_of_nonneg_left ?_ hpref_nn
        calc ∑ r ∈ Finset.range k, elemSym w P_mid r *
                ∑ j ∈ Finset.range (k - r), W_tot ^ j / (j.factorial : ℝ)
            ≤ ∑ r ∈ Finset.range k, (W_tot ^ r / (r.factorial : ℝ)) *
                ∑ j ∈ Finset.range (k - r), W_tot ^ j / (j.factorial : ℝ) :=
              Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right
                (elemSym_le_pow_div_factorial hw_nn r)
                (Finset.sum_nonneg fun _ _ ↦ by positivity)
          _ ≤ (2 : ℝ) ^ k * Real.exp W_tot := double_exp_partial_sum_le hW_nn k
    _ = ((∏ q ∈ P_mid, (1 - (1 : ℝ) / (q : ℝ))) * Real.exp W_tot) *
          (∑ s ∈ Mz.divisors, (1 : ℝ) / (s : ℝ)) * B_ap * (2 : ℝ) ^ k := by ring
    _ ≤ Real.exp 1 * (∑ s ∈ Mz.divisors, (1 : ℝ) / (s : ℝ)) * B_ap * (2 : ℝ) ^ k := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (prod_one_sub_inv_mul_exp_sum_le (fun q hq ↦ (hP_mid q hq).1) hsq)
              (Finset.sum_nonneg fun _ _ ↦ by positivity))
            hB_nn) (by positivity)

private lemma part_i_cover {m z k X₀ Kz : ℕ} {α ε y S : ℝ}
    (hm10 : 10 ≤ m) (hk_ge1 : 1 ≤ k)
    (hk_le_r : (k : ℝ) ≤ (1 + ε) * α * Real.log (m : ℝ))
    (hX0_eq : X₀ = ⌊Real.exp ((m : ℝ) ^ ((1 : ℝ) / 3))⌋₊)
    (hS_eq : S = Real.exp ((Real.log (m : ℝ)) ^ 2)) (hS_gt1 : 1 < S) (hKz_gt : S < (2 : ℝ) ^ Kz)
    (hexp_half : (Real.log (m : ℝ)) ^ 2 ≤ (m : ℝ) ^ ((1 : ℝ) / 2) / 2)
    (hpmax : 4 * (1 + ε) * α * Real.log (m : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 6))
    {P_mid P_hi : Finset ℕ} {Mz : ℕ}
    (hP_mid_eq : P_mid = (Finset.Ioc z ⌊y⌋₊).filter Nat.Prime)
    (hP_hi_eq : P_hi = (Finset.Ioc X₀ ⌊y⌋₊).filter Nat.Prime)
    (hP_mid_pr : ∀ q ∈ P_mid, q.Prime ∧ z < q)
    (hMz_eq : Mz = ∏ p ∈ Nat.primesLE z, p ^ Kz)
    (hL3 : 0 < Mz) (hy_eq : y = Real.exp ((m : ℝ) ^ α)) :
    ∀ n, n ∈ targetSet m α →
      n ∈ targetSet m (3 / 5) ∨
      (∃ q ∈ P_mid, q ^ 2 ∣ n) ∨
      (∃ s, s ∣ Mz ∧ S < (s : ℝ) ∧ s ∣ n) ∨
      k < (P_mid.filter (· ∣ n)).card ∨
      (∃ s ∈ Mz.divisors, ∃ U' ∈ P_mid.powerset, U'.card < k ∧
        ∃ p ∈ P_hi, p ∉ U' ∧ (s * (∏ q ∈ U', q) * p) % m = 1 % m ∧
        s ∣ n ∧ (∏ q ∈ U', q) ∣ n ∧ p ∣ n ∧ (P_mid.filter (· ∣ n)).card ≤ k) := by
  intro n hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := Nat.one_lt_cast.mpr (by omega)
  rcases Classical.em (n ∈ targetSet m (3 / 5)) with h1 | h1; · exact Or.inl h1
  rcases Classical.em (∃ q ∈ P_mid, q ^ 2 ∣ n) with h2 | h2; · exact Or.inr (Or.inl h2)
  rcases Classical.em (∃ s, s ∣ Mz ∧ S < (s : ℝ) ∧ s ∣ n) with h3 | h3
  · exact Or.inr (Or.inr (Or.inl h3))
  rcases Classical.em (k < (P_mid.filter (· ∣ n)).card) with h4 | h4
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
  rw [mem_targetSet_iff] at hn
  obtain ⟨d, hd, hdn⟩ := hn
  have hd_pos : 0 < d := divisorSet_pos hd
  rcases mem_divisorSet_iff.mp hd with ⟨hdmod, hd1, hdy⟩
  rw [← hy_eq] at hdy
  have hd_gt_half : Real.exp ((m : ℝ) ^ ((1 : ℝ) / 2)) < (d : ℝ) := by
    by_contra hle; push Not at hle
    have hlt_pow : (m : ℝ) ^ ((1 : ℝ) / 2) < (m : ℝ) ^ ((3 : ℝ) / 5) :=
      Real.rpow_lt_rpow_of_exponent_lt hm_gt1 (by norm_num)
    exact h1 (mem_targetSet_iff.mpr
      ⟨d, mem_divisorSet_iff.mpr ⟨hdmod, hd1, hle.trans_lt (Real.exp_lt_exp.mpr hlt_pow)⟩, hdn⟩)
  let s := ∏ p ∈ d.primeFactors.filter (· ≤ z), p ^ d.factorization p
  let U := d.primeFactors.filter (fun p ↦ z < p)
  have hs_pos : 0 < s := Finset.prod_pos fun p hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hd_eq : s * ∏ p ∈ U, p = d := by
    have hpart : d.primeFactors = d.primeFactors.filter (· ≤ z) ∪ U := by
      ext p; simp only [U, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hp ↦ (le_or_gt p z).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint (d.primeFactors.filter (· ≤ z)) U :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦
        Nat.not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hU_eq : ∏ p ∈ U, p ^ d.factorization p = ∏ p ∈ U, p :=
      Finset.prod_congr rfl fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpF, hpz⟩
        have hpr := Nat.prime_of_mem_primeFactors hpF
        have hpd := Nat.dvd_of_mem_primeFactors hpF
        have hple : p ≤ ⌊y⌋₊ := Nat.le_floor ((Nat.cast_le.mpr (Nat.le_of_dvd hd_pos hpd)).trans hdy.le)
        have hp_mid : p ∈ P_mid := by
          rw [hP_mid_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpz, hple⟩, hpr⟩
        have hfac_ge1 : 1 ≤ d.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpF)
        have hfac_le1 : d.factorization p ≤ 1 := by
          by_contra hgt; push Not at hgt
          exact h2 ⟨p, hp_mid, ((Nat.pow_dvd_pow p hgt).trans (Nat.ordProj_dvd d p)).trans hdn⟩
        rw [le_antisymm hfac_le1 hfac_ge1, pow_one]
    calc s * ∏ p ∈ U, p = s * ∏ p ∈ U, p ^ d.factorization p := by rw [hU_eq]
      _ = ∏ p ∈ d.primeFactors.filter (· ≤ z) ∪ U, p ^ d.factorization p := by
          rw [Finset.prod_union hdisj]
      _ = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by rw [← hpart]
      _ = d := (Nat.prod_primeFactors_pow_factorization hd_pos.ne').symm
  have hs_dvd_n : s ∣ n := dvd_trans ⟨∏ p ∈ U, p, hd_eq.symm⟩ hdn
  have hU_sub : U ⊆ P_mid := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpF, hpz⟩
    rw [hP_mid_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpz,
      Nat.le_floor ((Nat.cast_le.mpr (Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_primeFactors hpF))).trans hdy.le)⟩,
      Nat.prime_of_mem_primeFactors hpF⟩
  have hU_le_k : U.card ≤ k :=
    (Finset.card_le_card fun p hp ↦
      Finset.mem_filter.mpr ⟨hU_sub hp, (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1).trans hdn⟩).trans
      (le_of_not_gt h4)
  have hs_dvd_Mz' : s ∣ Mz := by
    rw [hMz_eq]
    have hsub : d.primeFactors.filter (· ≤ z) ⊆ Nat.primesLE z := fun p hp ↦
      Nat.mem_primesLE.mpr ⟨(Finset.mem_filter.mp hp).2,
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1⟩
    have hd1 : s ∣ ∏ p ∈ d.primeFactors.filter (· ≤ z), p ^ Kz := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
      have hpF := (Finset.mem_filter.mp hp).1
      have hpz := hsub hp
      by_contra hnot
      have hgt : Kz < d.factorization p := by
        by_contra hle; push Not at hle; exact hnot (Nat.pow_dvd_pow p hle)
      have hpow_dvd : p ^ Kz ∣ n :=
        ((Nat.pow_dvd_pow p hgt.le).trans (Nat.ordProj_dvd d p)).trans hdn
      have hpow_gt_S : S < ((p ^ Kz : ℕ) : ℝ) :=
        hKz_gt.trans_le (by
          have hle : 2 ^ Kz ≤ p ^ Kz :=
            Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hpF).two_le Kz
          have hle_r : ((2 ^ Kz : ℕ) : ℝ) ≤ ((p ^ Kz : ℕ) : ℝ) := Nat.cast_le.mpr hle
          rwa [Nat.cast_pow, Nat.cast_ofNat] at hle_r)
      exact h3 ⟨p ^ Kz, by rw [hMz_eq]; exact Finset.dvd_prod_of_mem (fun q ↦ q ^ Kz) hpz, hpow_gt_S, hpow_dvd⟩
    exact hd1.trans (Finset.prod_dvd_prod_of_subset _ _ (fun q ↦ q ^ Kz) hsub)
  have hs_le_S : (s : ℝ) ≤ S := by
    by_contra hgt; push Not at hgt
    exact h3 ⟨s, hs_dvd_Mz', hgt, hs_dvd_n⟩
  have hu_gt : Real.exp ((m : ℝ) ^ ((1 : ℝ) / 2) / 2) < ((∏ p ∈ U, p : ℕ) : ℝ) := by
    have hmul : (s : ℝ) * ((∏ p ∈ U, p : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hd_eq
    have hS_mul : S * Real.exp ((m : ℝ) ^ ((1 : ℝ) / 2) / 2) ≤
        Real.exp ((m : ℝ) ^ ((1 : ℝ) / 2)) := by
      rw [hS_eq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hexp_half])
    nlinarith [hs_le_S, hd_gt_half, hmul, hS_mul]
  have hU_ne : U.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.prod_empty, Nat.cast_one] at hu_gt
    have : 1 < Real.exp ((m : ℝ) ^ ((1 : ℝ) / 2) / 2) := Real.one_lt_exp_iff.mpr (by positivity)
    linarith
  let p := U.max' hU_ne
  have hp_mem : p ∈ U := Finset.max'_mem U hU_ne
  have hp_mid : p ∈ P_mid := hU_sub hp_mem
  have hu_le_pk : ∏ q ∈ U, q ≤ p ^ k := by
    have hprod_le : ∀ s : Finset ℕ, (∀ q ∈ s, q ≤ p) → ∏ q ∈ s, q ≤ p ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hall
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact Nat.mul_le_mul (hall a (Finset.mem_insert_self a s))
          (ih fun q hq ↦ hall q (Finset.mem_insert_of_mem hq))
    exact (hprod_le U fun q hq ↦ Finset.le_max' U q hq).trans
      (Nat.pow_le_pow_right (hP_mid_pr p hp_mid).1.pos hU_le_k)
  have hp_gt_X0 : X₀ < p := by
    have h1 : Real.exp ((m : ℝ) ^ ((1 : ℝ) / 2) / 2) < (p : ℝ) ^ k :=
      hu_gt.trans_le (by exact_mod_cast hu_le_pk)
    have h2 : (m : ℝ) ^ ((1 : ℝ) / 2) / 2 < (k : ℝ) * Real.log (p : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) h1
      rwa [Real.log_exp, Real.log_pow] at this
    have h3 : (m : ℝ) ^ ((1 : ℝ) / 3) < Real.log (p : ℝ) := by
      have hpow : (m : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ ((1 : ℝ) / 3) =
          (m : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hm_pos]; norm_num
      have h4 : 2 * (k : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
        calc 2 * (k : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 3)
            ≤ 4 * (1 + ε) * α * Real.log (m : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right (by linarith [hk_le_r]) (by positivity)
          _ ≤ (m : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ ((1 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right hpmax (by positivity)
          _ = (m : ℝ) ^ ((1 : ℝ) / 2) := hpow
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_ge1
      nlinarith
    have h4 : Real.exp ((m : ℝ) ^ ((1 : ℝ) / 3)) < (p : ℝ) := by
      have := Real.exp_lt_exp.mpr h3
      rwa [Real.exp_log (Nat.cast_pos.mpr (hP_mid_pr p hp_mid).1.pos)] at this
    rw [hX0_eq]; exact (Nat.floor_lt (Real.exp_pos _).le).mpr h4
  have hp_hi : p ∈ P_hi := by
    rw [hP_hi_eq]
    have hp_le : p ≤ ⌊y⌋₊ := by
      have hm := hp_mid; rw [hP_mid_eq] at hm
      exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt_X0, hp_le⟩, (hP_mid_pr p hp_mid).1⟩
  let U' := U.erase p
  have hU'_card : U'.card < k := by rw [Finset.card_erase_of_mem hp_mem]; omega
  have hprod_eq : s * (∏ q ∈ U', q) * p = d := by
    rw [mul_assoc, Finset.prod_erase_mul U (fun q ↦ q) hp_mem]; exact hd_eq
  refine ⟨s, Nat.mem_divisors.mpr ⟨hs_dvd_Mz', hL3.ne'⟩,
    U', Finset.mem_powerset.mpr ((Finset.erase_subset p U).trans hU_sub), hU'_card,
    p, hp_hi, Finset.notMem_erase p U, by rw [hprod_eq]; exact hdmod,
    hs_dvd_n,
    dvd_trans ⟨s * p, by rw [← hprod_eq]; ring⟩ hdn,
    (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp_mem).1).trans hdn,
    le_of_not_gt h4⟩

private lemma tendsto_log_div_rpow (c : ℝ) (hc : 0 < c) :
    Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ) ^ c) atTop (𝓝 0) := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hlin : Tendsto (fun t : ℝ ↦ t / Real.exp (c * t)) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hc)
    have h1 : Tendsto (fun t : ℝ ↦ (1 / c) * ((c * t) ^ 1 * Real.exp (-(c * t)))) atTop (𝓝 0) := by
      simpa using h0.const_mul (1 / c)
    refine h1.congr fun t ↦ ?_
    rw [Real.exp_neg]; field_simp [hc.ne']
  refine (hlin.comp hlog).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  dsimp [Function.comp]; rw [mul_comm c (Real.log (m : ℝ)), ← Real.rpow_def_of_pos hm_pos]

private lemma part_i_U_tendsto {α ε B_M C_tot C_sm : ℝ}
    (hα_pos : 0 < α) (hε_pos : 0 < ε) (hC_tot_pos : 0 < C_tot) (hC_sm_pos : 0 < C_sm)
    (hε_bound : (1 + ε) * α * Real.log 2 < 1 - 2 * ε) :
    Tendsto (fun m : ℕ ↦
      ((m : ℝ) ^ ((3 : ℝ) / 5) + 1) / (m : ℝ) +
      8 / Real.log (m : ℝ) +
      (Real.log (Real.log (m : ℝ)) + (|B_M| + 2 * (Real.log 4 + 4) / Real.log 2 + 8)) / Real.log (m : ℝ) +
      32 / (ε ^ 2 * α * Real.log (m : ℝ)) +
      Real.exp 1 * C_sm * Real.log (Real.log (m : ℝ)) *
        ((α + 1) * Real.log (m : ℝ) * C_tot * Real.log (m : ℝ) / (m : ℝ)) *
        (m : ℝ) ^ ((1 + ε) * α * Real.log 2)) atTop (𝓝 0) := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hnat
  let C_s : ℝ := |B_M| + 2 * (Real.log 4 + 4) / Real.log 2 + 8
  have ht1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ ((3 : ℝ) / 5) + 1) / (m : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(2 : ℝ) / 5)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp hnat
        |>.congr fun m ↦ by dsimp [Function.comp]; congr 1; ring
    have h2 : Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hnat
    have hsum : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(2 : ℝ) / 5) + ((m : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using h1.add h2
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [add_div, ← Real.rpow_sub_one hm_pos.ne', one_div]; congr 2; norm_num
  have ht2 : Tendsto (fun m : ℕ ↦ 8 / Real.log (m : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hlog).const_mul 8
  have ht3 : Tendsto (fun m : ℕ ↦
      (Real.log (Real.log (m : ℝ)) + C_s) / Real.log (m : ℝ)) atTop (𝓝 0) := by
    have ha : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hb : Tendsto (fun x : ℝ ↦ C_s / x) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul C_s
    have hc : Tendsto (fun x : ℝ ↦ (Real.log x / x + C_s / x)) atTop (𝓝 0) := by
      simpa using ha.add hb
    exact (hc.comp hlog).congr fun m ↦ by dsimp [Function.comp]; ring
  have ht4 : Tendsto (fun m : ℕ ↦ 32 / (ε ^ 2 * α * Real.log (m : ℝ))) atTop (𝓝 0) := by
    have hc : Tendsto (fun m : ℕ ↦ (32 / (ε ^ 2 * α)) * (Real.log (m : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hlog).const_mul (32 / (ε ^ 2 * α))
    exact hc.congr fun m ↦ by field_simp
  have ht5 : Tendsto (fun m : ℕ ↦
      Real.exp 1 * C_sm * Real.log (Real.log (m : ℝ)) *
        ((α + 1) * Real.log (m : ℝ) * C_tot * Real.log (m : ℝ) / (m : ℝ)) *
        (m : ℝ) ^ ((1 + ε) * α * Real.log 2)) atTop (𝓝 0) := by
    have hc := ((tendsto_log_div_rpow (2 * ε / 3) (by positivity)).pow 3).const_mul
      ((α + 1) * Real.exp 1 * C_sm * C_tot)
    refine squeeze_zero' ?_ ?_ (by simpa using hc)
    · filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
      have hlm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      have hllm : 0 ≤ Real.log (Real.log (m : ℝ)) := by
        refine Real.log_nonneg ?_
        rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
        have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by linarith))
      positivity
    · filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hlm_gt1 : 1 < Real.log (m : ℝ) := by
        rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
        have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
      have hll_le : Real.log (Real.log (m : ℝ)) ≤ Real.log (m : ℝ) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hrpow_le : (m : ℝ) ^ ((1 + ε) * α * Real.log 2) / (m : ℝ) ≤
          1 / (m : ℝ) ^ (2 * ε) := by
        rw [div_le_div_iff₀ hm_pos (Real.rpow_pos_of_pos hm_pos _), one_mul,
          ← Real.rpow_add hm_pos]
        calc (m : ℝ) ^ ((1 + ε) * α * Real.log 2 + 2 * ε)
            ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (by omega : 1 ≤ m)) (by linarith)
          _ = (m : ℝ) := Real.rpow_one _
      have hcube : (Real.log (m : ℝ) / (m : ℝ) ^ (2 * ε / 3)) ^ 3 =
          (Real.log (m : ℝ)) ^ 3 / (m : ℝ) ^ (2 * ε) := by
        rw [div_pow, ← Real.rpow_natCast ((m : ℝ) ^ (2 * ε / 3)) 3, ← Real.rpow_mul hm_pos.le]
        congr 2; push_cast; ring
      rw [hcube]
      calc Real.exp 1 * C_sm * Real.log (Real.log (m : ℝ)) *
              ((α + 1) * Real.log (m : ℝ) * C_tot * Real.log (m : ℝ) / (m : ℝ)) *
              (m : ℝ) ^ ((1 + ε) * α * Real.log 2)
          = ((α + 1) * Real.exp 1 * C_sm * C_tot) *
              (Real.log (Real.log (m : ℝ)) * (Real.log (m : ℝ)) ^ 2) *
              ((m : ℝ) ^ ((1 + ε) * α * Real.log 2) / (m : ℝ)) := by ring
        _ ≤ ((α + 1) * Real.exp 1 * C_sm * C_tot) * ((Real.log (m : ℝ)) ^ 3) *
              (1 / (m : ℝ) ^ (2 * ε)) := by
            refine mul_le_mul ?_ hrpow_le (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left
              (by nlinarith [hll_le, sq_nonneg (Real.log (m : ℝ))]) (by positivity)
        _ = ((α + 1) * Real.exp 1 * C_sm * C_tot) *
              ((Real.log (m : ℝ)) ^ 3 / (m : ℝ) ^ (2 * ε)) := by ring
  simpa using (((ht1.add ht2).add ht3).add ht4).add ht5


open Classical in
private lemma part_i_B2_le {m z Msq : ℕ} {P_mid : Finset ℕ}
    (hm_log_pos : 0 < Real.log (m : ℝ)) (hz_ge2 : 2 ≤ z)
    (hz_gt_half : Real.log (m : ℝ) / 2 ≤ (z : ℝ))
    (hL2 : 0 < Msq) (hMsq_eq : Msq = ∏ q ∈ P_mid, q ^ 2)
    (hP_mid_pr : ∀ q ∈ P_mid, q.Prime ∧ z < q)
    (hsq_mid : ∑ q ∈ P_mid, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 4 / (z : ℝ)) :
    (((Finset.range Msq).filter (fun n ↦ ∃ q ∈ P_mid, q ^ 2 ∣ n)).card : ℝ) / (Msq : ℝ) ≤
      8 / Real.log (m : ℝ) := by
  have h1 := card_range_exists_dvd_div_le (D := P_mid.image (fun x : ℕ ↦ x ^ 2)) hL2 fun x hx ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨pow_pos (hP_mid_pr q hq).1.pos 2, hMsq_eq ▸ Finset.dvd_prod_of_mem (· ^ 2) hq⟩
  have hcard_le : ((Finset.range Msq).filter (fun n ↦ ∃ q ∈ P_mid, q ^ 2 ∣ n)).card ≤
      ((Finset.range Msq).filter (fun n ↦ ∃ d ∈ P_mid.image (fun x : ℕ ↦ x ^ 2), d ∣ n)).card :=
    Finset.card_le_card_of_injOn id (fun n hn ↦ by
      have hn' := Finset.mem_filter.mp hn
      obtain ⟨q, hq, hqd⟩ := hn'.2
      simp only [Finset.mem_coe, Finset.mem_filter]
      exact ⟨hn'.1, q ^ 2, Finset.mem_image_of_mem _ hq, hqd⟩)
      (fun _ _ _ _ h ↦ h)
  have h1' : (((Finset.range Msq).filter (fun n ↦ ∃ d ∈ P_mid.image (fun x : ℕ ↦ x ^ 2), d ∣ n)).card : ℝ) /
      (Msq : ℝ) ≤ ∑ x ∈ P_mid.image (fun x : ℕ ↦ x ^ 2), (1 : ℝ) / (x : ℝ) := by
    convert h1
  have hsum_img : ∑ x ∈ P_mid.image (fun x : ℕ ↦ x ^ 2), (1 : ℝ) / (x : ℝ) =
      ∑ q ∈ P_mid, (1 : ℝ) / (q : ℝ) ^ 2 := by
    rw [Finset.sum_image (f := fun x : ℕ ↦ (1 : ℝ) / (x : ℝ)) (g := fun x : ℕ ↦ x ^ 2)
      (fun q₁ _ q₂ _ h ↦ Nat.pow_left_injective (by norm_num) h)]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
  have hdiv_z : 4 / (z : ℝ) ≤ 8 / Real.log (m : ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.zero_lt_succ 1) hz_ge2)) hm_log_pos]
    linarith [hz_gt_half]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg _)).trans
    ((h1'.trans_eq hsum_img).trans (hsq_mid.trans hdiv_z))

open Classical in
private lemma part_i_B3_le {m z Kz Mz : ℕ} {S B_M : ℝ}
    (hlog_m_ge : 100 ≤ Real.log (m : ℝ)) (hll_m_ge : 10 ≤ Real.log (Real.log (m : ℝ)))
    (hz_ge2 : 2 ≤ z) (hz_gt_half : Real.log (m : ℝ) / 2 ≤ (z : ℝ))
    (hz_le_log : (z : ℝ) ≤ Real.log (m : ℝ))
    (hMz_eq : Mz = ∏ p ∈ Nat.primesLE z, p ^ Kz)
    (hS_gt1 : 1 < S) (hlogS : Real.log S = (Real.log (m : ℝ)) ^ 2)
    (hMert : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) - B_M| ≤
        2 * (Real.log 4 + 4) / Real.log x) :
    (((Finset.range Mz).filter (fun n ↦ ∃ s, s ∣ Mz ∧ S < (s : ℝ) ∧ s ∣ n)).card : ℝ) / (Mz : ℝ) ≤
      (Real.log (Real.log (m : ℝ)) + (|B_M| + 2 * (Real.log 4 + 4) / Real.log 2 + 8)) /
        Real.log (m : ℝ) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  subst hMz_eq
  have h1 := smooth_tail_density_le (z := z) (K := Kz) (S := S) hS_gt1
  have hsum_log : ∑ p ∈ Nat.primesLE z, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤
      Real.log (z : ℝ) * (Real.log (Real.log (z : ℝ)) +
        (|B_M| + 2 * (Real.log 4 + 4) / Real.log 2 + 8)) := by
    have hle_lz : ∑ p ∈ Nat.primesLE z, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤
        Real.log (z : ℝ) * ∑ p ∈ Nat.primesLE z, (1 : ℝ) / ((p : ℝ) - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primesLE hp).two_le
      have hpl : Real.log (p : ℝ) ≤ Real.log (z : ℝ) :=
        Real.log_le_log (by linarith) (by exact_mod_cast (Nat.mem_primesLE.mp hp).1)
      rw [show Real.log (z : ℝ) * ((1 : ℝ) / ((p : ℝ) - 1)) = Real.log (z : ℝ) / ((p : ℝ) - 1) by ring]
      exact div_le_div_of_nonneg_right hpl (by linarith)
    have hsplit : ∑ p ∈ Nat.primesLE z, (1 : ℝ) / ((p : ℝ) - 1) =
        (∑ p ∈ Nat.primesLE z, (1 : ℝ) / (p : ℝ)) +
        ∑ p ∈ Nat.primesLE z, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdiff : ∑ p ∈ Nat.primesLE z, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ)) ≤ 8 := by
      have hsub : Nat.primesLE z ⊆ (Finset.Ioc 1 z).filter Nat.Prime := fun p hp ↦
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨(Nat.prime_of_mem_primesLE hp).one_lt, (Nat.mem_primesLE.mp hp).1⟩,
          Nat.prime_of_mem_primesLE hp⟩
      exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ by
        have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Finset.mem_filter.mp hp).2.two_le
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))).trans
        (sum_primes_Ioc_inv_sub_one_sub_inv_le Nat.one_pos)).trans (by norm_num)
    have hM := (abs_le.mp (hMert (z : ℝ) (by exact_mod_cast hz_ge2))).2
    rw [Nat.floor_natCast] at hM
    have herr : 2 * (Real.log 4 + 4) / Real.log (z : ℝ) ≤ 2 * (Real.log 4 + 4) / Real.log 2 :=
      div_le_div_of_nonneg_left (by positivity) hlog2_pos
        (Real.log_le_log (by norm_num) (by exact_mod_cast hz_ge2))
    have hBM : B_M ≤ |B_M| := le_abs_self B_M
    exact hle_lz.trans (mul_le_mul_of_nonneg_left (by linarith)
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z))))
  have hlog_z_le : Real.log (z : ℝ) ≤ Real.log (Real.log (m : ℝ)) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) hz_le_log
  have hll_z_le : Real.log (Real.log (z : ℝ)) ≤ Real.log (Real.log (m : ℝ)) := by
    have h1 : Real.log (Real.log (z : ℝ)) ≤ Real.log (Real.log (Real.log (m : ℝ))) :=
      Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < z))) hlog_z_le
    have h2 : Real.log (Real.log (m : ℝ)) ≤ Real.log (m : ℝ) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    exact h1.trans (Real.log_le_log (by linarith) h2)
  have hll_le_l : Real.log (Real.log (m : ℝ)) ≤ Real.log (m : ℝ) :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  rw [hlogS] at h1
  have hC_nn : 0 ≤ Real.log (Real.log (m : ℝ)) + (|B_M| + 2 * (Real.log 4 + 4) / Real.log 2 + 8) := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  calc _ ≤ (∑ p ∈ Nat.primesLE z, Real.log (p : ℝ) / ((p : ℝ) - 1)) / (Real.log (m : ℝ)) ^ 2 := h1
    _ ≤ (Real.log (z : ℝ) * (Real.log (Real.log (z : ℝ)) +
          (|B_M| + 2 * (Real.log 4 + 4) / Real.log 2 + 8))) / (Real.log (m : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right hsum_log (by positivity)
    _ ≤ (Real.log (m : ℝ) * (Real.log (Real.log (m : ℝ)) +
          (|B_M| + 2 * (Real.log 4 + 4) / Real.log 2 + 8))) / (Real.log (m : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul (hlog_z_le.trans hll_le_l) (by linarith)
            (by
              have hll_z_nn : 0 ≤ Real.log (Real.log (z : ℝ)) := by
                have hlog_z_ge : Real.log (Real.log (m : ℝ)) - Real.log 2 ≤ Real.log (z : ℝ) := by
                  have := Real.log_le_log (by linarith) hz_gt_half
                  rwa [Real.log_div (by linarith) (by norm_num)] at this
                exact Real.log_nonneg (by linarith [hll_m_ge, Real.log_two_lt_d9])
              have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
              positivity)
            (by linarith)) (by positivity)
    _ = (Real.log (Real.log (m : ℝ)) + (|B_M| + 2 * (Real.log 4 + 4) / Real.log 2 + 8)) /
          Real.log (m : ℝ) := by field_simp [show Real.log (m : ℝ) ≠ 0 by linarith]


open Classical in
private lemma part_i_B5_le {m z k X₀ Kz Mz Mmid : ℕ} {α ε y C_tot C_sm C_sw : ℝ}
    {P_mid P_hi : Finset ℕ}
    (hm10 : 10 ≤ m) (hα_pos : 0 < α)
    (hlog_m_ge : 100 ≤ Real.log (m : ℝ))
    (hm3_big : max 10 (max (256 * C_sw + 100) (2 * Real.log 2 + 4)) ≤ (m : ℝ) ^ ((1 : ℝ) / 3))
    (hC_tot_pos : 0 < C_tot) (hC_sm_pos : 0 < C_sm) (hC_sw_pos : 0 < C_sw)
    (hz_ge2 : 2 ≤ z) (hz_le_log : (z : ℝ) ≤ Real.log (m : ℝ))
    (hX0_ge3 : 3 ≤ X₀) (hX0_le_y : X₀ ≤ ⌊y⌋₊)
    (hX0_ge_half : Real.exp ((m : ℝ) ^ ((1 : ℝ) / 3)) / 2 ≤ (X₀ : ℝ))
    (hlog_X0_ge : (m : ℝ) ^ ((1 : ℝ) / 3) / 2 ≤ Real.log (X₀ : ℝ))
    (hP_mid_pr : ∀ q ∈ P_mid, q.Prime ∧ z < q)
    (hP_hi_eq : P_hi = (Finset.Ioc X₀ ⌊y⌋₊).filter Nat.Prime)
    (hP_hi_sub : P_hi ⊆ P_mid)
    (hMz_eq : Mz = ∏ p ∈ Nat.primesLE z, p ^ Kz)
    (hMmid_eq : Mmid = ∏ q ∈ P_mid, q)
    (hy_eq : y = Real.exp ((m : ℝ) ^ α))
    (hk_le_r : (k : ℝ) ≤ (1 + ε) * α * Real.log (m : ℝ))
    (hsq_mid_half : ∑ q ∈ P_mid, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / 2)
    (hmsw : 20 / Real.sqrt (Real.exp ((m : ℝ) ^ ((1 : ℝ) / 3)) / 2) ≤ 1 / (2 * (m : ℝ)))
    (hTot : ∀ n : ℕ, 2 ≤ n → (n : ℝ) / (n.totient : ℝ) ≤ C_tot * Real.log (n : ℝ))
    (hProdSm : ∀ n : ℕ, 2 ≤ n → ∏ p ∈ Nat.primesLE n, (p : ℝ) / ((p : ℝ) - 1) ≤ C_sm * Real.log (n : ℝ))
    (hSW : ∀ a b m r : ℕ, 3 ≤ a → a ≤ b → 1 ≤ m → (m : ℝ) ≤ (Real.log (a : ℝ)) ^ ((5 : ℝ) + 2) →
      r.Coprime m →
      |(∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m), (1 : ℝ) / ((p : ℝ) - 1)) -
        (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) / (m.totient : ℝ)| ≤
        C_sw / (Real.log (a : ℝ)) ^ (5 : ℝ) + 20 / Real.sqrt (a : ℝ)) :
    (((Finset.range (Mz * Mmid)).filter (fun n ↦
      ∃ s ∈ Mz.divisors, ∃ U' ∈ P_mid.powerset, U'.card < k ∧
        ∃ p ∈ P_hi, p ∉ U' ∧ (s * (∏ q ∈ U', q) * p) % m = 1 % m ∧
        s ∣ n ∧ (∏ q ∈ U', q) ∣ n ∧ p ∣ n ∧ (P_mid.filter (· ∣ n)).card ≤ k)).card : ℝ) /
      ((Mz * Mmid : ℕ) : ℝ) ≤
      Real.exp 1 * C_sm * Real.log (Real.log (m : ℝ)) *
        ((α + 1) * Real.log (m : ℝ) * C_tot * Real.log (m : ℝ) / (m : ℝ)) *
        (m : ℝ) ^ ((1 + ε) * α * Real.log 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  subst hMz_eq; subst hMmid_eq; subst hP_hi_eq; subst hy_eq
  set y := Real.exp ((m : ℝ) ^ α)
  set Mz := ∏ p ∈ Nat.primesLE z, p ^ Kz
  set Mmid := ∏ q ∈ P_mid, q
  set P_hi := (Finset.Ioc X₀ ⌊y⌋₊).filter Nat.Prime
  let B_ap : ℝ := (α + 1) * Real.log (m : ℝ) / (m.totient : ℝ)
  have hB_ap_nn : 0 ≤ B_ap := by positivity
  have hAP : ∀ r : ℕ, r.Coprime m →
      ∑ p ∈ P_hi.filter (fun p ↦ p % m = r % m), (1 : ℝ) / ((p : ℝ) - 1) ≤ B_ap := by
    intro r hcop
    have hm_le_pow : (m : ℝ) ≤ (Real.log (X₀ : ℝ)) ^ ((5 : ℝ) + 2) := by
      have h1 : (m : ℝ) ^ ((1 : ℝ) / 3) / 2 ≤ Real.log (X₀ : ℝ) := hlog_X0_ge
      have hpow := pow_le_pow_left₀ (by positivity) h1 7
      have h7 : ((m : ℝ) ^ ((1 : ℝ) / 3) / 2) ^ 7 = (m : ℝ) ^ ((7 : ℝ) / 3) / 128 := by
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
      have hge_m : (m : ℝ) ≤ (m : ℝ) ^ ((7 : ℝ) / 3) / 128 := by
        rw [le_div_iff₀ (by norm_num)]
        have hm43 : (128 : ℝ) ≤ (m : ℝ) ^ ((4 : ℝ) / 3) := by
          have h10 : (10 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) := (le_max_left _ _).trans hm3_big
          have h4 := pow_le_pow_left₀ (by norm_num) h10 4
          have hp4 : ((m : ℝ) ^ ((1 : ℝ) / 3)) ^ 4 = (m : ℝ) ^ ((4 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
          linarith
        have hadd : (m : ℝ) * (m : ℝ) ^ ((4 : ℝ) / 3) = (m : ℝ) ^ ((7 : ℝ) / 3) := by
          rw [show (m : ℝ) * (m : ℝ) ^ ((4 : ℝ) / 3) = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ ((4 : ℝ) / 3) by rw [Real.rpow_one]]
          rw [← Real.rpow_add hm_pos]; norm_num
        nlinarith
      have hcast : ((Real.log (X₀ : ℝ)) ^ 7 : ℝ) = (Real.log (X₀ : ℝ)) ^ ((5 : ℝ) + 2) := by
        norm_cast
      linarith [hpow, h7, hge_m, hcast]
    have hsw := (abs_le.mp (hSW X₀ ⌊y⌋₊ m r hX0_ge3 hX0_le_y (by omega) hm_le_pow hcop)).2
    have hll_diff : Real.log (Real.log (⌊y⌋₊ : ℝ)) - Real.log (Real.log (X₀ : ℝ)) ≤
        α * Real.log (m : ℝ) := by
      have hly : Real.log (⌊y⌋₊ : ℝ) ≤ (m : ℝ) ^ α := by
        have := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < ⌊y⌋₊)) (Nat.floor_le (Real.exp_pos _).le)
        rwa [Real.log_exp] at this
      have hlly : Real.log (Real.log (⌊y⌋₊ : ℝ)) ≤ α * Real.log (m : ℝ) := by
        have hpos : 0 < Real.log (⌊y⌋₊ : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊y⌋₊))
        have := Real.log_le_log hpos hly
        rwa [Real.log_rpow hm_pos] at this
      have hllx : 0 ≤ Real.log (Real.log (X₀ : ℝ)) := by
        have h10 : (10 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) := (le_max_left _ _).trans hm3_big
        exact Real.log_nonneg (by linarith [hlog_X0_ge, h10])
      linarith
    have herr1 : C_sw / (Real.log (X₀ : ℝ)) ^ (5 : ℝ) ≤ 1 / (2 * (m : ℝ)) := by
      have h10 : (10 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) := (le_max_left _ _).trans hm3_big
      have hlogX_pos : 0 < Real.log (X₀ : ℝ) := by linarith [hlog_X0_ge, h10]
      have hpow := pow_le_pow_left₀ (by positivity) hlog_X0_ge 5
      have h5 : ((m : ℝ) ^ ((1 : ℝ) / 3) / 2) ^ 5 = (m : ℝ) ^ ((5 : ℝ) / 3) / 32 := by
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
      have hge : 64 * C_sw * (m : ℝ) ≤ (m : ℝ) ^ ((5 : ℝ) / 3) := by
        have h256 : 256 * C_sw + 100 ≤ (m : ℝ) ^ ((1 : ℝ) / 3) :=
          (le_max_left _ _).trans ((le_max_right _ _).trans hm3_big)
        have h23 : 64 * C_sw ≤ (m : ℝ) ^ ((2 : ℝ) / 3) := by
          have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 256 * C_sw + 100) h256 2
          have hp2 : ((m : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (m : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
          rw [hp2] at hsq
          have hexp : 64 * C_sw ≤ (256 * C_sw + 100) ^ 2 := by
            have := sq_nonneg C_sw; linarith
          exact hexp.trans hsq
        have hadd : (m : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3) = (m : ℝ) ^ ((5 : ℝ) / 3) := by
          rw [show (m : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3) = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3) by rw [Real.rpow_one]]
          rw [← Real.rpow_add hm_pos]; norm_num
        calc 64 * C_sw * (m : ℝ)
            ≤ (m : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ) := mul_le_mul_of_nonneg_right h23 hm_pos.le
          _ = (m : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3) := mul_comm _ _
          _ = (m : ℝ) ^ ((5 : ℝ) / 3) := hadd
      have hcast : ((Real.log (X₀ : ℝ)) ^ 5 : ℝ) = (Real.log (X₀ : ℝ)) ^ (5 : ℝ) := by norm_cast
      rw [← hcast, div_le_div_iff₀ (pow_pos hlogX_pos 5) (by linarith)]
      rw [h5] at hpow
      calc C_sw * (2 * (m : ℝ))
          = (64 * C_sw * (m : ℝ)) / 32 := by ring
        _ ≤ (m : ℝ) ^ ((5 : ℝ) / 3) / 32 := div_le_div_of_nonneg_right hge (by norm_num)
        _ ≤ (Real.log (X₀ : ℝ)) ^ 5 := hpow
        _ = 1 * (Real.log (X₀ : ℝ)) ^ 5 := (one_mul _).symm
    have herr2 : 20 / Real.sqrt (X₀ : ℝ) ≤ 1 / (2 * (m : ℝ)) :=
      (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt hX0_ge_half)).trans hmsw
    have htot_le : (m.totient : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.totient_le m
    have h1m : 1 / (m : ℝ) ≤ Real.log (m : ℝ) / (m.totient : ℝ) := by
      have htot_pos : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
      rw [div_le_div_iff₀ hm_pos htot_pos]
      calc (1 : ℝ) * (m.totient : ℝ) = (m.totient : ℝ) := one_mul _
        _ ≤ (m : ℝ) := htot_le
        _ = 1 * (m : ℝ) := (one_mul _).symm
        _ ≤ Real.log (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right (by linarith [hlog_m_ge]) hm_pos.le
    have hmain_le : (Real.log (Real.log (⌊y⌋₊ : ℝ)) - Real.log (Real.log (X₀ : ℝ))) /
        (m.totient : ℝ) ≤ α * Real.log (m : ℝ) / (m.totient : ℝ) :=
      div_le_div_of_nonneg_right hll_diff (Nat.cast_nonneg _)
    dsimp [B_ap]
    have hhalf_sum : (1 : ℝ) / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) = 1 / (m : ℝ) := by
      field_simp [hm_pos.ne']; ring
    have hsum_err : C_sw / (Real.log (X₀ : ℝ)) ^ (5 : ℝ) + 20 / Real.sqrt (X₀ : ℝ) ≤
        1 / (m : ℝ) := by linarith [herr1, herr2, hhalf_sum]
    have hadd_ap : α * Real.log (m : ℝ) / (m.totient : ℝ) + Real.log (m : ℝ) / (m.totient : ℝ) =
        (α + 1) * Real.log (m : ℝ) / (m.totient : ℝ) := by ring
    have hsum_eq : ∑ p ∈ P_hi.filter (fun p ↦ p % m = r % m), (1 : ℝ) / ((p : ℝ) - 1) =
        ∑ p ∈ (Finset.Ioc X₀ ⌊y⌋₊).filter (fun p ↦ p.Prime ∧ p % m = r % m), (1 : ℝ) / ((p : ℝ) - 1) :=
      Finset.sum_congr (by ext p; simp only [P_hi, Finset.mem_filter, and_assoc]) fun _ _ ↦ rfl
    rw [hsum_eq]
    linarith [hsw, hmain_le, hsum_err, h1m, hadd_ap]
  have hgood := good_set_density_le (m := m) (z := z) (K := Kz) (k := k)
    (P_mid := P_mid) (P_hi := P_hi) (B_ap := B_ap)
    (by omega) hB_ap_nn hP_mid_pr hP_hi_sub hsq_mid_half hAP
  have hsm : ∑ s ∈ Mz.divisors, (1 : ℝ) / (s : ℝ) ≤ C_sm * Real.log (Real.log (m : ℝ)) :=
    (sum_dvd_prod_pow_inv_le (fun p hp ↦ Nat.prime_of_mem_primesLE hp) Kz).trans
      ((hProdSm z hz_ge2).trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) hz_le_log) hC_sm_pos.le))
  have hB_ap_le : B_ap ≤ (α + 1) * Real.log (m : ℝ) * C_tot * Real.log (m : ℝ) / (m : ℝ) := by
    dsimp [B_ap]
    have htot_pos : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hinv : 1 / (m.totient : ℝ) ≤ C_tot * Real.log (m : ℝ) / (m : ℝ) := by
      have h := hTot m (by omega)
      rw [div_le_div_iff₀ htot_pos hm_pos]
      rw [div_le_iff₀ htot_pos] at h; linarith
    calc (α + 1) * Real.log (m : ℝ) / (m.totient : ℝ)
        = (α + 1) * Real.log (m : ℝ) * (1 / (m.totient : ℝ)) := by ring
      _ ≤ (α + 1) * Real.log (m : ℝ) * (C_tot * Real.log (m : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by ring
  have h2k : (2 : ℝ) ^ k ≤ (m : ℝ) ^ ((1 + ε) * α * Real.log 2) := by
    rw [Real.rpow_def_of_pos hm_pos, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.mpr ?_
    calc Real.log 2 * (k : ℝ)
        ≤ Real.log 2 * ((1 + ε) * α * Real.log (m : ℝ)) := mul_le_mul_of_nonneg_left hk_le_r hlog2_pos.le
      _ = Real.log (m : ℝ) * ((1 + ε) * α * Real.log 2) := by ring
  have hll_nn : 0 ≤ Real.log (Real.log (m : ℝ)) := Real.log_nonneg (by linarith [hlog_m_ge])
  have hlm_nn : 0 ≤ Real.log (m : ℝ) := by linarith [hlog_m_ge]
  have hstep1 : Real.exp 1 * ∑ s ∈ Mz.divisors, (1 : ℝ) / (s : ℝ) ≤
      Real.exp 1 * C_sm * Real.log (Real.log (m : ℝ)) :=
    (mul_le_mul_of_nonneg_left hsm (Real.exp_pos 1).le).trans_eq (by ring)
  exact hgood.trans (mul_le_mul
    (mul_le_mul hstep1 hB_ap_le hB_ap_nn (by positivity))
    h2k (by positivity) (by positivity))


open Classical in
private lemma part_i_B4_le {m z k Mmid : ℕ} {α ε y B_M C_mert : ℝ} {P_mid : Finset ℕ}
    (hm10 : 10 ≤ m) (hα_pos : 0 < α) (hα1 : 1 ≤ α) (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1)
    (hlog_m_ge : 100 ≤ Real.log (m : ℝ)) (hll_m_ge : 10 ≤ Real.log (Real.log (m : ℝ)))
    (hlog_big : max 100 (max (8 / (ε * α)) (2 * C_mert / (ε * α))) ≤ Real.log (m : ℝ))
    (hC_mert_eq : C_mert = 2 * (Real.log 4 + 4) + 2 * (Real.log 4 + 4) / Real.log 2 + 2 * |B_M| + 2)
    (hz_ge2 : 2 ≤ z) (hz_gt_half : Real.log (m : ℝ) / 2 ≤ (z : ℝ))
    (hz_le_X0 : z ≤ ⌊y⌋₊)
    (hy_eq : y = Real.exp ((m : ℝ) ^ α))
    (hP_mid_eq : P_mid = (Finset.Ioc z ⌊y⌋₊).filter Nat.Prime)
    (hP_mid_pr : ∀ q ∈ P_mid, q.Prime ∧ z < q)
    (hMmid_eq : Mmid = ∏ q ∈ P_mid, q)
    (hL4 : 0 < Mmid)
    (hk_gt_r : (1 + ε) * α * Real.log (m : ℝ) - 1 < (k : ℝ))
    (hMert : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) - B_M| ≤
        2 * (Real.log 4 + 4) / Real.log x) :
    (((Finset.range Mmid).filter (fun n ↦ k < (P_mid.filter (· ∣ n)).card)).card : ℝ) / (Mmid : ℝ) ≤
      32 / (ε ^ 2 * α * Real.log (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hX0_le_y : ⌊y⌋₊ ≤ ⌊y⌋₊ := le_rfl
  subst hMmid_eq; subst hP_mid_eq; subst hy_eq
  set y := Real.exp ((m : ℝ) ^ α)
  set P_mid := (Finset.Ioc z ⌊y⌋₊).filter Nat.Prime
  set Mmid := ∏ q ∈ P_mid, q
  subst hC_mert_eq
  set C_mert : ℝ := 2 * (Real.log 4 + 4) + 2 * (Real.log 4 + 4) / Real.log 2 + 2 * |B_M| + 2
  set μ := ∑ q ∈ P_mid, (1 : ℝ) / (q : ℝ)
  have hμ_eq : μ = (∑ q ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / (q : ℝ)) -
      ∑ q ∈ Nat.primesLE z, (1 : ℝ) / (q : ℝ) := by
    have hpart : Nat.primesLE ⌊y⌋₊ = Nat.primesLE z ∪ P_mid := by
      ext q; simp only [Nat.mem_primesLE, Finset.mem_union, P_mid, Finset.mem_filter, Finset.mem_Ioc]
      have hz_fl : z ≤ ⌊y⌋₊ := hz_le_X0
      constructor
      · rintro ⟨hle, hq⟩
        by_cases hqz : q ≤ z
        · exact Or.inl ⟨hqz, hq⟩
        · exact Or.inr ⟨⟨by omega, hle⟩, hq⟩
      · rintro (⟨hqz, hq⟩ | ⟨⟨_, hle⟩, hq⟩)
        · exact ⟨hqz.trans hz_fl, hq⟩
        · exact ⟨hle, hq⟩
    have hdisj : Disjoint (Nat.primesLE z) P_mid := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      have := (Nat.mem_primesLE.mp h1).1; have := (hP_mid_pr q h2).2; omega
    rw [hpart, Finset.sum_union hdisj]; ring
  have hy_ge2 : 2 ≤ y := by
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (by omega : 1 ≤ m)
    have h1 : (m : ℝ) ≤ (m : ℝ) ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_le hm1_r hα1
    linarith [Real.add_one_le_exp ((m : ℝ) ^ α), hm1_r.trans h1]
  have hMy := (abs_le.mp (hMert y hy_ge2)).2
  have hMz := (abs_le.mp (hMert (z : ℝ) (Nat.cast_le.mpr hz_ge2))).1
  rw [Nat.floor_natCast] at hMz
  have hlog_y : Real.log y = (m : ℝ) ^ α := Real.log_exp _
  have hll_y : Real.log (Real.log y) = α * Real.log (m : ℝ) := by
    rw [hlog_y, Real.log_rpow hm_pos]
  have hlog_z_ge : Real.log (Real.log (m : ℝ)) - Real.log 2 ≤ Real.log (z : ℝ) := by
    have := Real.log_le_log (by linarith) hz_gt_half
    rwa [Real.log_div (by linarith) (by norm_num)] at this
  have hll_z_ge : 0 ≤ Real.log (Real.log (z : ℝ)) :=
    Real.log_nonneg (by linarith [hll_m_ge, Real.log_two_lt_d9])
  have herr_y : 2 * (Real.log 4 + 4) / Real.log y ≤ 2 * (Real.log 4 + 4) := by
    rw [hlog_y]
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (by omega : 1 ≤ m)
    have h1 : (m : ℝ) ≤ (m : ℝ) ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_le hm1_r hα1
    exact div_le_self (by positivity) (hm1_r.trans h1)
  have herr_z : 2 * (Real.log 4 + 4) / Real.log (z : ℝ) ≤ 2 * (Real.log 4 + 4) / Real.log 2 :=
    div_le_div_of_nonneg_left (by positivity) hlog2_pos
      (Real.log_le_log (by norm_num) (Nat.cast_le.mpr hz_ge2))
  have hμ_le : μ ≤ α * Real.log (m : ℝ) + C_mert := by
    have hBM : |B_M| ≥ 0 := abs_nonneg B_M
    dsimp [C_mert]
    linarith [hμ_eq, hMy, hMz, hll_y, hll_z_ge, herr_y, herr_z, hBM]
  have hC_half : C_mert ≤ (ε / 2) * α * Real.log (m : ℝ) := by
    have h1 : 2 * C_mert / (ε * α) ≤ Real.log (m : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hlog_big
    have h2 := (div_le_iff₀ (by positivity : 0 < ε * α)).mp h1
    linarith
  have hgap : (ε / 4) * α * Real.log (m : ℝ) ≤ (k : ℝ) - μ := by
    have h1 : 8 / (ε * α) ≤ Real.log (m : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlog_big
    have h2 : 8 ≤ ε * α * Real.log (m : ℝ) := by
      have := (div_le_iff₀ (by positivity : 0 < ε * α)).mp h1
      linarith
    linarith [hk_gt_r, hμ_le, hC_half, h2]
  have ht_pos : 0 < (ε / 4) * α * Real.log (m : ℝ) := by positivity
  let Q₄ (n : ℕ) : Prop := k < (P_mid.filter (· ∣ n)).card
  have hsub : (Finset.range Mmid).filter Q₄ ⊆
      (P_mid.powerset.filter (fun P ↦ (ε / 4) * α * Real.log (m : ℝ) ≤ |(P.card : ℝ) - μ|)).biUnion
        fun P ↦ (Finset.range Mmid).filter (fun n ↦ ∀ q ∈ P_mid, q ∣ n ↔ q ∈ P) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnR, hgt⟩
    let P := P_mid.filter (· ∣ n)
    refine Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩,
      Finset.mem_filter.mpr ⟨hnR, fun q hq ↦ by simp [P, hq]⟩⟩
    have h1 : (k : ℝ) < (P.card : ℝ) := by exact_mod_cast hgt
    exact (hgap.trans (by linarith)).trans (le_abs_self _)
  have hcard_le : (((Finset.range Mmid).filter Q₄).card : ℝ) / (Mmid : ℝ) ≤
      ∑ P ∈ P_mid.powerset.filter (fun P ↦ (ε / 4) * α * Real.log (m : ℝ) ≤ |(P.card : ℝ) - μ|),
        primeProb P_mid P := by
    calc _ ≤ (∑ P ∈ P_mid.powerset.filter (fun P ↦
            (ε / 4) * α * Real.log (m : ℝ) ≤ |(P.card : ℝ) - μ|),
            (((Finset.range Mmid).filter (fun n ↦ ∀ q ∈ P_mid, q ∣ n ↔ q ∈ P)).card : ℝ)) /
            (Mmid : ℝ) :=
          div_le_div_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le)
            (Nat.cast_nonneg _)
      _ = ∑ P ∈ P_mid.powerset.filter (fun P ↦
            (ε / 4) * α * Real.log (m : ℝ) ≤ |(P.card : ℝ) - μ|),
            (((Finset.range Mmid).filter (fun n ↦ ∀ q ∈ P_mid, q ∣ n ↔ q ∈ P)).card : ℝ) /
            (Mmid : ℝ) := Finset.sum_div _ _ _
      _ = _ := Finset.sum_congr rfl fun P hP ↦
            card_primeEvent_div_eq_primeProb (fun q hq ↦ (hP_mid_pr q hq).1)
              (Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1)
  have htail := primeProb_card_tail_le (fun q hq ↦ (hP_mid_pr q hq).1) ht_pos
  have hμ_upper : μ ≤ 2 * α * Real.log (m : ℝ) := by
    have hε2 : ε / 2 ≤ 1 := by linarith [hε_le1]
    have hεα : (ε / 2) * α * Real.log (m : ℝ) ≤ 1 * α * Real.log (m : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε2 hα_pos.le) (by linarith [hlog_m_ge])
    linarith [hμ_le, hC_half, hεα]
  calc (((Finset.range Mmid).filter Q₄).card : ℝ) / (Mmid : ℝ)
      ≤ μ / ((ε / 4) * α * Real.log (m : ℝ)) ^ 2 := hcard_le.trans htail
    _ ≤ (2 * α * Real.log (m : ℝ)) / ((ε / 4) * α * Real.log (m : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right hμ_upper (by positivity)
    _ = 32 / (ε ^ 2 * α * Real.log (m : ℝ)) := by
        field_simp [hε_pos.ne', hα_pos.ne', show Real.log (m : ℝ) ≠ 0 by linarith]; ring


/-- Main proof of `Erdos697.erdos_697.parts.i`: `α < 1 / log 2 → δ(·, α) → 0`. -/
theorem erdos_697_part_i_proof {α : ℝ} (hα : α < 1 / Real.log (2 : ℝ)) :
    Tendsto (fun m : ℕ ↦ deltaVal m α) atTop (𝓝 0) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  by_cases hα1 : α < 1
  · have hlim : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ α + 1) / (m : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (α - 1)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).comp tendsto_natCast_atTop_atTop
          |>.congr fun m ↦ by dsimp [Function.comp]; congr 1; ring
      have h2 : Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hsum : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (α - 1) + ((m : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa using h1.add h2
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      rw [add_div, ← Real.rpow_sub_one hm_pos.ne', one_div]
    refine squeeze_zero' (Eventually.of_forall fun m ↦ deltaVal_nonneg m α) ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    exact (delta_lt_proof m α hm).le
  · push Not at hα1
    have hα_pos : 0 < α := by linarith
    have hαl2 : α * Real.log 2 < 1 := by
      have := (lt_div_iff₀ hlog2_pos).mp hα; linarith
    let ε : ℝ := (1 - α * Real.log 2) / (4 + 2 * α * Real.log 2)
    have hαl2_nn : 0 ≤ α * Real.log 2 := mul_nonneg hα_pos.le hlog2_pos.le
    have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    have hε_bound : (1 + ε) * α * Real.log 2 < 1 - 2 * ε := by
      have hden : 0 < 4 + 2 * α * Real.log 2 := by linarith
      have : ε * (α * Real.log 2 + 2) = (1 - α * Real.log 2) / 2 := by
        dsimp [ε]; field_simp [hden.ne']; ring
      linarith
    obtain ⟨B_M, hMert⟩ := exists_mertens_second
    obtain ⟨C_tot, hC_tot_pos, hTot⟩ := exists_div_totient_le_log
    obtain ⟨C_sm, hC_sm_pos, hProdSm⟩ := exists_prod_primesLE_div_sub_one_le
    obtain ⟨C_sw, hC_sw_pos, hSW⟩ := exists_sum_primes_Ioc_mod_inv_sub_one_approx 5 (by norm_num)
    let U (m : ℕ) : ℝ :=
      ((m : ℝ) ^ ((3 : ℝ) / 5) + 1) / (m : ℝ) +
      8 / Real.log (m : ℝ) +
      (Real.log (Real.log (m : ℝ)) + (|B_M| + 2 * (Real.log 4 + 4) / Real.log 2 + 8)) / Real.log (m : ℝ) +
      32 / (ε ^ 2 * α * Real.log (m : ℝ)) +
      Real.exp 1 * C_sm * Real.log (Real.log (m : ℝ)) *
        ((α + 1) * Real.log (m : ℝ) * C_tot * Real.log (m : ℝ) / (m : ℝ)) *
        (m : ℝ) ^ ((1 + ε) * α * Real.log 2)
    have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
    have hlog := Real.tendsto_log_atTop.comp hnat
    have hll := Real.tendsto_log_atTop.comp hlog
    have hU_tend : Tendsto U atTop (𝓝 0) :=
      part_i_U_tendsto hα_pos hε_pos hC_tot_pos hC_sm_pos hε_bound
    refine squeeze_zero' (Eventually.of_forall fun m ↦ deltaVal_nonneg m α) ?_ hU_tend
    -- Eventual hypotheses on `m`
    let C_mert : ℝ := 2 * (Real.log 4 + 4) + 2 * (Real.log 4 + 4) / Real.log 2 + 2 * |B_M| + 2
    have hε_le1 : ε ≤ 1 := by
      dsimp [ε]; exact (div_le_one (by linarith)).mpr (by linarith)
    have hev_log : ∀ᶠ m : ℕ in atTop,
        max 100 (max (8 / (ε * α)) (2 * C_mert / (ε * α))) ≤
          Real.log (m : ℝ) := hlog.eventually_ge_atTop _
    have hev_ll : ∀ᶠ m : ℕ in atTop,
        max 10 (Real.log (Real.log 3) + 2) ≤ Real.log (Real.log (m : ℝ)) := hll.eventually_ge_atTop _
    have hev_m_third : ∀ᶠ m : ℕ in atTop,
        max 10 (max (256 * C_sw + 100) (2 * (Real.log 2) + 4)) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hnat).eventually_ge_atTop _
    have hev_exp_half : ∀ᶠ m : ℕ in atTop,
        2 * (Real.log (m : ℝ)) ^ 2 ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
      filter_upwards [(tendsto_log_div_rpow (1 / 4) (by norm_num)).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), eventually_ge_atTop (1 : ℕ)] with m hlt hm1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have h1 : Real.log (m : ℝ) ≤ (1 / 2) * (m : ℝ) ^ ((1 : ℝ) / 4) :=
        ((div_lt_iff₀ (Real.rpow_pos_of_pos hm_pos _)).mp hlt).le
      have hsq : (Real.log (m : ℝ)) ^ 2 ≤ ((1 / 2) * (m : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hm1)) h1 2
      have hpow : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (m : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
      nlinarith [hsq, hpow]
    have hev_pmax : ∀ᶠ m : ℕ in atTop,
        4 * (1 + ε) * α * Real.log (m : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 6) := by
      filter_upwards [(tendsto_log_div_rpow (1 / 6) (by norm_num)).eventually
        (gt_mem_nhds (by positivity : 0 < 1 / (4 * (1 + ε) * α))),
        eventually_ge_atTop (1 : ℕ)] with m hlt hm1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have h1 : Real.log (m : ℝ) ≤ (1 / (4 * (1 + ε) * α)) * (m : ℝ) ^ ((1 : ℝ) / 6) :=
        ((div_lt_iff₀ (Real.rpow_pos_of_pos hm_pos _)).mp hlt).le
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * (1 + ε) * α)
      have hne : (4 * (1 + ε) * α : ℝ) ≠ 0 := by positivity
      field_simp [hne] at hmul; linarith
    have hev_exp_X0 : ∀ᶠ m : ℕ in atTop,
        1600 ≤ Real.exp ((m : ℝ) ^ ((1 : ℝ) / 3)) :=
      (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hnat))
        |>.eventually_ge_atTop 1600
    have hev_m_sw : ∀ᶠ m : ℕ in atTop,
        20 / Real.sqrt (Real.exp ((m : ℝ) ^ ((1 : ℝ) / 3)) / 2) ≤ 1 / (2 * (m : ℝ)) := by
      have hlim : Tendsto (fun m : ℕ ↦ (m : ℝ) * Real.exp (-((1 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 3)))
          atTop (𝓝 0) := by
        have ht : Tendsto (fun t : ℝ ↦ (2 * t) ^ 3 * Real.exp (-t)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun t : ℝ ↦ 8 * (t ^ 3 * Real.exp (-t))) atTop (𝓝 0) := by
            simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul 8
          exact h0.congr fun t ↦ by ring
        have hcomp := ht.comp (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hnat)
          |>.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
        refine hcomp.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        dsimp [Function.comp]
        have hcub : (2 * ((1 / 2) * (m : ℝ) ^ ((1 : ℝ) / 3))) ^ 3 = (m : ℝ) := by
          rw [show 2 * ((1 / 2) * (m : ℝ) ^ ((1 : ℝ) / 3)) = (m : ℝ) ^ ((1 : ℝ) / 3) by ring,
            ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
        rw [hcub]; ring_nf
      filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 80)),
        eventually_ge_atTop (1 : ℕ)] with m hlt hm1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hsq : Real.sqrt (Real.exp ((m : ℝ) ^ ((1 : ℝ) / 3)) / 2) =
          Real.exp ((1 / 2) * (m : ℝ) ^ ((1 : ℝ) / 3)) / Real.sqrt 2 := by
        rw [Real.sqrt_div (Real.exp_pos _).le, show Real.sqrt (Real.exp ((m : ℝ) ^ ((1 : ℝ) / 3))) =
          Real.exp ((1 / 2) * (m : ℝ) ^ ((1 : ℝ) / 3)) by
          rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf]
      rw [hsq, div_div_eq_mul_div, div_le_div_iff₀ (Real.exp_pos _) (by linarith)]
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith [Real.sqrt_nonneg 2]
      have hmul : (m : ℝ) * Real.exp (-((1 / 2) * (m : ℝ) ^ ((1 : ℝ) / 3))) ≤ 1 / 80 := by
        simpa [neg_mul] using hlt.le
      rw [Real.exp_neg] at hmul
      have hm_le : (m : ℝ) ≤ Real.exp ((1 / 2) * (m : ℝ) ^ ((1 : ℝ) / 3)) / 80 := by
        have := (mul_inv_le_iff₀ (Real.exp_pos _)).mp hmul; linarith
      nlinarith [hm_le, hsq2]
    filter_upwards [eventually_ge_atTop (10 : ℕ), hev_log, hev_ll, hev_m_third,
      hev_exp_half, hev_pmax, hev_exp_X0, hev_m_sw] with
      m hm10 hlog_big hll_big hm3_big hexp_half hpmax hexpX0 hmsw
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hlog_m_ge : 100 ≤ Real.log (m : ℝ) := (le_max_left _ _).trans hlog_big
    have hll_m_ge : 10 ≤ Real.log (Real.log (m : ℝ)) := (le_max_left _ _).trans hll_big
    set y : ℝ := Real.exp ((m : ℝ) ^ α)
    set z : ℕ := ⌊Real.log (m : ℝ)⌋₊
    set S : ℝ := Real.exp ((Real.log (m : ℝ)) ^ 2)
    set k : ℕ := ⌊(1 + ε) * α * Real.log (m : ℝ)⌋₊
    set X₀ : ℕ := ⌊Real.exp ((m : ℝ) ^ ((1 : ℝ) / 3))⌋₊
    set Kz : ℕ := ⌈(Real.log (m : ℝ)) ^ 2 / Real.log 2⌉₊ + 1
    set P_mid : Finset ℕ := (Finset.Ioc z ⌊y⌋₊).filter Nat.Prime
    set P_hi : Finset ℕ := (Finset.Ioc X₀ ⌊y⌋₊).filter Nat.Prime
    set Mz : ℕ := ∏ p ∈ Nat.primesLE z, p ^ Kz
    set Mmid : ℕ := ∏ q ∈ P_mid, q
    set Msq : ℕ := ∏ q ∈ P_mid, q ^ 2
    -- Basic parameter inequalities
    have hz_ge2 : 2 ≤ z := Nat.le_floor (by linarith : (2 : ℝ) ≤ Real.log (m : ℝ))
    have hz_gt_half : Real.log (m : ℝ) / 2 ≤ (z : ℝ) := by
      have := Nat.lt_floor_add_one (Real.log (m : ℝ)); linarith
    have hz_le_log : (z : ℝ) ≤ Real.log (m : ℝ) := Nat.floor_le (by linarith)
    have hS_gt1 : 1 < S := Real.one_lt_exp_iff.mpr (by positivity)
    have hlogS : Real.log S = (Real.log (m : ℝ)) ^ 2 := Real.log_exp _
    have hKz_gt : S < (2 : ℝ) ^ Kz := by
      have h1 : (Real.log (m : ℝ)) ^ 2 / Real.log 2 < (Kz : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_succ_self _)
      have h2 : (Real.log (m : ℝ)) ^ 2 < (Kz : ℝ) * Real.log 2 :=
        (div_lt_iff₀ hlog2_pos).mp h1
      calc S = Real.exp ((Real.log (m : ℝ)) ^ 2) := rfl
        _ < Real.exp ((Kz : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr h2
        _ = (2 : ℝ) ^ Kz := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
    have hX0_ge_half : Real.exp ((m : ℝ) ^ ((1 : ℝ) / 3)) / 2 ≤ (X₀ : ℝ) := by
      have := Nat.lt_floor_add_one (Real.exp ((m : ℝ) ^ ((1 : ℝ) / 3))); linarith
    have hX0_ge3 : 3 ≤ X₀ := Nat.le_floor (by linarith : (3 : ℝ) ≤ Real.exp ((m : ℝ) ^ ((1 : ℝ) / 3)))
    have hlog_X0_ge : (m : ℝ) ^ ((1 : ℝ) / 3) / 2 ≤ Real.log (X₀ : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hX0_ge_half
      rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
      have h2 : 2 * Real.log 2 ≤ (m : ℝ) ^ ((1 : ℝ) / 3) :=
        (by linarith [le_max_right (256 * C_sw + 100) (2 * Real.log 2 + 4)] :
          2 * Real.log 2 ≤ max (256 * C_sw + 100) (2 * Real.log 2 + 4)).trans
          ((le_max_right _ _).trans hm3_big)
      linarith
    have hlog_X0_gt_log_z : Real.log (m : ℝ) ≤ Real.log (X₀ : ℝ) := by
      have hle : (m : ℝ) ^ ((1 : ℝ) / 6) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) (by norm_num)
      have h4 : 4 ≤ 4 * (1 + ε) * α := by nlinarith [hα1, hε_pos]
      have hlog_nn : 0 ≤ Real.log (m : ℝ) := by linarith [hlog_m_ge]
      have hmul : 4 * Real.log (m : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) := by
        nlinarith [hpmax, hle, h4, hlog_nn]
      linarith [hlog_X0_ge, hmul, hlog_nn]
    have hz_le_X0 : z ≤ X₀ := by
      have hz_r : (z : ℝ) ≤ Real.log (m : ℝ) := hz_le_log
      have hX0_r : Real.log (m : ℝ) ≤ (X₀ : ℝ) :=
        hlog_X0_gt_log_z.trans ((Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < X₀))).trans
          (by linarith))
      exact_mod_cast hz_r.trans hX0_r
    have hX0_le_y : X₀ ≤ ⌊y⌋₊ := by
      refine Nat.floor_mono (Real.exp_le_exp.mpr ?_)
      have h1 : (m : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ) ^ α :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) (by linarith)
      exact h1
    have hP_hi_sub : P_hi ⊆ P_mid := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hz_le_X0 (Finset.mem_Ioc.mp hI).1,
        (Finset.mem_Ioc.mp hI).2⟩, hpr⟩
    have hP_mid_pr : ∀ q ∈ P_mid, q.Prime ∧ z < q := fun q hq ↦
      ⟨(Finset.mem_filter.mp hq).2, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1⟩
    have hsq_mid : ∑ q ∈ P_mid, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 4 / (z : ℝ) :=
      sum_primes_Ioc_inv_sq_le (by omega)
    have hsq_half : ∑ q ∈ P_mid, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / 2 :=
      hsq_mid.trans (by
        have hz8 : (8 : ℝ) ≤ (z : ℝ) := by linarith [hz_gt_half, hlog_m_ge]
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith)
    have hk_ge1 : 1 ≤ k := by
      have h1 : (1 : ℝ) ≤ (1 + ε) * α * Real.log (m : ℝ) := by
        calc (1 : ℝ) ≤ 1 * 1 * 100 := by norm_num
          _ ≤ (1 + ε) * α * Real.log (m : ℝ) :=
              mul_le_mul (mul_le_mul (by linarith) hα1 (by norm_num) (by linarith))
                hlog_m_ge (by norm_num) (by linarith [mul_nonneg (show 0 ≤ 1 + ε by linarith) hα_pos.le])
      exact Nat.le_floor (by simpa using h1)
    have hk_le_r : (k : ℝ) ≤ (1 + ε) * α * Real.log (m : ℝ) := Nat.floor_le (by positivity)
    have hk_gt_r : (1 + ε) * α * Real.log (m : ℝ) - 1 < (k : ℝ) := by
      have := Nat.lt_floor_add_one ((1 + ε) * α * Real.log (m : ℝ)); linarith
    -- Define the five periodic predicates
    let Q₁ (n : ℕ) : Prop := n ∈ targetSet m (3 / 5)
    let Q₂ (n : ℕ) : Prop := ∃ q ∈ P_mid, q ^ 2 ∣ n
    let Q₃ (n : ℕ) : Prop := ∃ s, s ∣ Mz ∧ S < (s : ℝ) ∧ s ∣ n
    let Q₄ (n : ℕ) : Prop := k < (P_mid.filter (· ∣ n)).card
    let Q₅ (n : ℕ) : Prop :=
      ∃ s ∈ Mz.divisors, ∃ U' ∈ P_mid.powerset, U'.card < k ∧
        ∃ p ∈ P_hi, p ∉ U' ∧ (s * (∏ q ∈ U', q) * p) % m = 1 % m ∧
        s ∣ n ∧ (∏ q ∈ U', q) ∣ n ∧ p ∣ n ∧ (P_mid.filter (· ∣ n)).card ≤ k
    classical
    have hL2 : 0 < Msq := Finset.prod_pos fun q hq ↦ pow_pos (hP_mid_pr q hq).1.pos 2
    have hL3 : 0 < Mz := Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primesLE hp).pos Kz
    have hL4 : 0 < Mmid := Finset.prod_pos fun q hq ↦ (hP_mid_pr q hq).1.pos
    have hL5 : 0 < Mz * Mmid := Nat.mul_pos hL3 hL4
    have hp1 : ∀ n, Q₁ (n + targetPeriod m (3 / 5)) ↔ Q₁ n :=
      targetSet_periodic_of_dvd fun _ hd ↦ dvd_targetPeriod hd
    have hp2 : ∀ n, Q₂ (n + Msq) ↔ Q₂ n := fun n ↦
      exists_congr fun q ↦ and_congr_right fun hq ↦
        have hd := Finset.dvd_prod_of_mem (fun x ↦ x ^ 2) hq
        ⟨fun h ↦ (Nat.dvd_add_left hd).mp h, fun h ↦ Nat.dvd_add h hd⟩
    have hp3 : ∀ n, Q₃ (n + Mz) ↔ Q₃ n := fun n ↦
      exists_congr fun s ↦ and_congr_right fun hsM ↦ and_congr_right fun _ ↦
        ⟨fun h ↦ (Nat.dvd_add_left hsM).mp h, fun h ↦ Nat.dvd_add h hsM⟩
    have hp4 : ∀ n, Q₄ (n + Mmid) ↔ Q₄ n := fun n ↦ by
      have hf : P_mid.filter (· ∣ n + Mmid) = P_mid.filter (· ∣ n) := by
        ext q; simp only [Finset.mem_filter]
        refine and_congr_right fun hq ↦ ?_
        have hd := Finset.dvd_prod_of_mem id hq
        exact ⟨fun h ↦ (Nat.dvd_add_left hd).mp h, fun h ↦ Nat.dvd_add h hd⟩
      simp [Q₄, hf]
    have hp5 : ∀ n, Q₅ (n + Mz * Mmid) ↔ Q₅ n := fun n ↦ by
      refine exists_congr fun s ↦ and_congr_right fun hs ↦ exists_congr fun U' ↦
        and_congr_right fun hU' ↦ and_congr_right fun _ ↦ exists_congr fun p ↦
        and_congr_right fun hp ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      have hsL : s ∣ Mz * Mmid := (Nat.dvd_of_mem_divisors hs).trans (dvd_mul_right Mz Mmid)
      have hUL : (∏ q ∈ U', q) ∣ Mz * Mmid :=
        (Finset.prod_dvd_prod_of_subset _ _ (fun x ↦ x) (Finset.mem_powerset.mp hU')).trans
          (dvd_mul_left Mmid Mz)
      have hpL : p ∣ Mz * Mmid :=
        (Finset.dvd_prod_of_mem (fun x ↦ x) (hP_hi_sub hp)).trans (dvd_mul_left Mmid Mz)
      have hf : P_mid.filter (· ∣ n + Mz * Mmid) = P_mid.filter (· ∣ n) := by
        ext q; simp only [Finset.mem_filter]
        refine and_congr_right fun hq ↦ ?_
        have hd : q ∣ Mz * Mmid :=
          (Finset.dvd_prod_of_mem (fun x ↦ x) hq).trans (dvd_mul_left Mmid Mz)
        exact ⟨fun h ↦ (Nat.dvd_add_left hd).mp h, fun h ↦ Nat.dvd_add h hd⟩
      refine and_congr ⟨fun h ↦ (Nat.dvd_add_left hsL).mp h, fun h ↦ Nat.dvd_add h hsL⟩
        (and_congr ⟨fun h ↦ (Nat.dvd_add_left hUL).mp h, fun h ↦ Nat.dvd_add h hUL⟩
          (and_congr ⟨fun h ↦ (Nat.dvd_add_left hpL).mp h, fun h ↦ Nat.dvd_add h hpL⟩
            (by rw [hf])))
    -- Covering lemma: every `n ∈ targetSet m α` lies in `Q₁ ∨ Q₂ ∨ Q₃ ∨ Q₄ ∨ Q₅`
    have hcover : ∀ n, n ∈ targetSet m α → Q₁ n ∨ Q₂ n ∨ Q₃ n ∨ Q₄ n ∨ Q₅ n :=
      part_i_cover hm10 hk_ge1 hk_le_r rfl rfl hS_gt1 hKz_gt
        (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]; exact hexp_half)
        hpmax rfl rfl hP_mid_pr rfl hL3 rfl
    -- Apply periodic subadditivity
    have hdelta_le := deltaVal_le_sum_five_periodic
      (targetPeriod_pos m (3 / 5)) hL2 hL3 hL4 hL5 hp1 hp2 hp3 hp4 hp5 hcover
    -- Bound each of the 5 terms!
    have hB1 : (((Finset.range (targetPeriod m (3 / 5))).filter Q₁).card : ℝ) /
        (targetPeriod m (3 / 5) : ℝ) ≤ ((m : ℝ) ^ ((3 : ℝ) / 5) + 1) / (m : ℝ) :=
      (delta_lt_proof m (3 / 5) (lt_of_lt_of_le (Nat.zero_lt_succ 9) hm10)).le
    have hB2 := part_i_B2_le (by linarith) hz_ge2 hz_gt_half hL2 rfl hP_mid_pr hsq_mid
    have hB3 := part_i_B3_le (Kz := Kz) (Mz := Mz) hlog_m_ge hll_m_ge hz_ge2 hz_gt_half hz_le_log rfl hS_gt1 hlogS hMert
    have hB4 := part_i_B4_le hm10 hα_pos hα1 hε_pos hε_le1 hlog_m_ge hll_m_ge hlog_big rfl
      hz_ge2 hz_gt_half (hz_le_X0.trans hX0_le_y) rfl rfl hP_mid_pr rfl hL4 hk_gt_r hMert
    have hsq_mid_half : ∑ q ∈ P_mid, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / 2 :=
      hsq_mid.trans (by
        have hz8 : (8 : ℝ) ≤ (z : ℝ) := by
          have : 8 ≤ z := Nat.le_floor (by linarith : (8 : ℝ) ≤ Real.log (m : ℝ))
          exact_mod_cast this
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    have hB5 := part_i_B5_le (Kz := Kz) (Mz := Mz) hm10 hα_pos hlog_m_ge hm3_big hC_tot_pos hC_sm_pos hC_sw_pos
      hz_ge2 hz_le_log hX0_ge3 hX0_le_y hX0_ge_half hlog_X0_ge
      hP_mid_pr rfl hP_hi_sub rfl rfl rfl hk_le_r hsq_mid_half hmsw hTot hProdSm hSW
    exact hdelta_le.trans (add_le_add (add_le_add (add_le_add (add_le_add hB1 hB2) hB3) hB4) hB5)

end JSP000568
