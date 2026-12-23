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

public import Mathlib
import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import TauCeti.NumberTheory.Chebyshev.Mertens
import TauCeti.NumberTheory.Chebyshev.PrimeTail

/-!
# Shared Density, CRT, Chebyshev, Elementary Symmetric, and Siegel–Walfisz Tools for JSP-000568

Clean-room Lean 4 infrastructure for Erdős Problem #697 (`[Ha92]` Hall 1992):
- Periodic set natural density, `density_exists_proof`, `deltaVal`, and `delta_lt_proof`.
- Exact CRT prime-divisibility distribution and independent-Bernoulli Chebyshev tail bound.
- Elementary symmetric sum `elemSym` upper/lower sandwich against `W^r / r!`.
- Uniform reciprocal prime sum in arithmetic progressions via Siegel–Walfisz and discrete Abel
  summation (for both `1 / p` and `1 / (p - 1)`).
-/

@[expose] public section

open Filter Set Real Finset ArithmeticFunction
open scoped Topology

namespace JSP000568

/-! ### 1. Target set, periodicity, `density_exists`, `deltaVal`, and `delta_lt` -/

/-- The finite set of divisors `d ≡ 1 (mod m)` with `1 < d < exp(m^α)`. -/
noncomputable def divisorSet (m : ℕ) (α : ℝ) : Finset ℕ :=
  open scoped Classical in
  (Finset.Ioo 1 ⌈Real.exp ((m : ℝ) ^ α)⌉₊).filter (fun d ↦ d ≡ 1 [MOD m])

/-- The set of naturals divisible by some `d ≡ 1 (mod m)` with `1 < d < exp(m^α)`. -/
def targetSet (m : ℕ) (α : ℝ) : Set ℕ :=
  {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ n}

lemma mem_divisorSet_iff {m d : ℕ} {α : ℝ} :
    d ∈ divisorSet m α ↔ d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (Real.exp ((m : ℝ) ^ α)) := by
  classical
  simp only [divisorSet, Finset.mem_filter, Finset.mem_Ioo, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨h1, h2⟩, hmod⟩
    exact ⟨hmod, by exact_mod_cast h1, (Nat.lt_ceil.mp h2)⟩
  · rintro ⟨hmod, h1, h2⟩
    exact ⟨⟨by exact_mod_cast h1, Nat.lt_ceil.mpr h2⟩, hmod⟩

lemma mem_targetSet_iff {m n : ℕ} {α : ℝ} :
    n ∈ targetSet m α ↔ ∃ d ∈ divisorSet m α, d ∣ n := by
  simp only [targetSet, Set.mem_ofPred_eq, mem_divisorSet_iff]
  tauto

lemma divisorSet_pos {m d : ℕ} {α : ℝ} (hd : d ∈ divisorSet m α) : 0 < d := by
  have := (mem_divisorSet_iff.mp hd).2.1
  have : 1 < d := by exact_mod_cast this
  omega

/-- Period of `targetSet m α`. -/
noncomputable def targetPeriod (m : ℕ) (α : ℝ) : ℕ :=
  ∏ d ∈ divisorSet m α, d

lemma targetPeriod_pos (m : ℕ) (α : ℝ) : 0 < targetPeriod m α :=
  Finset.prod_pos fun _ hd ↦ divisorSet_pos hd

lemma dvd_targetPeriod {m d : ℕ} {α : ℝ} (hd : d ∈ divisorSet m α) : d ∣ targetPeriod m α :=
  Finset.dvd_prod_of_mem id hd

lemma targetSet_periodic_of_dvd {m L : ℕ} {α : ℝ} (hL : ∀ d ∈ divisorSet m α, d ∣ L) (n : ℕ) :
    n + L ∈ targetSet m α ↔ n ∈ targetSet m α := by
  simp only [mem_targetSet_iff]
  refine exists_congr fun d ↦ and_congr_right fun hd ↦ ?_
  have hdL := hL d hd
  exact ⟨fun h ↦ (Nat.dvd_add_left hdL).mp h, fun h ↦ Nat.dvd_add h hdL⟩

/-- Natural density formula for any periodic predicate `P : ℕ → Prop` with period `L ≥ 1`. -/
lemma tendsto_periodic_density {L : ℕ} (hL : 0 < L) {P : ℕ → Prop} [DecidablePred P]
    (hper : ∀ n : ℕ, P (n + L) ↔ P n) :
    Tendsto (fun b : ℕ ↦ (((Finset.range b).filter P).card : ℝ) / (b : ℝ))
      atTop (𝓝 ((((Finset.range L).filter P).card : ℝ) / (L : ℝ))) := by
  have hper_mul : ∀ (q r : ℕ), P (q * L + r) ↔ P r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * L + r = (q * L + r) + L by ring, hper, ih]
  have hcard_split : ∀ (q r : ℕ),
      ((Finset.range (q * L + r)).filter P).card =
        q * ((Finset.range L).filter P).card + ((Finset.range r).filter P).card := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * L + r = (q * L + r) + L by ring]
      have hdisj : Disjoint ((Finset.range (q * L + r)).filter P)
          (((Finset.range L).map ⟨fun i ↦ q * L + r + i, fun _ _ h ↦ Nat.add_left_cancel h⟩).filter P) := by
        refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
        have hx1 := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp h2).1
        exact absurd hx1 (not_lt.mpr (Nat.le_add_right _ _))
      have hunion : (Finset.range (q * L + r + L)).filter P =
          (Finset.range (q * L + r)).filter P ∪
          (((Finset.range L).map ⟨fun i ↦ q * L + r + i, fun _ _ h ↦ Nat.add_left_cancel h⟩).filter P) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_map]
        constructor
        · rintro ⟨hx, hPx⟩
          by_cases h : x < q * L + r
          · exact Or.inl ⟨h, hPx⟩
          · exact Or.inr ⟨⟨x - (q * L + r), by omega, Nat.add_sub_of_le (le_of_not_gt h)⟩, hPx⟩
        · rintro (⟨hx, hPx⟩ | ⟨⟨i, hi, rfl⟩, hPx⟩)
          · exact ⟨by omega, hPx⟩
          · exact ⟨by change q * L + r + i < q * L + r + L; omega, hPx⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, ih]
      have htail : (((Finset.range L).map ⟨fun i ↦ q * L + r + i, fun _ _ h ↦ Nat.add_left_cancel h⟩).filter P).card =
          ((Finset.range L).filter P).card := by
        let f (i : ℕ) : ℕ := (r + i) % L
        rw [Finset.filter_map, Finset.card_map]
        refine Finset.card_bij (fun i _ ↦ f i) ?_ ?_ ?_
        · intro i hi
          rcases Finset.mem_filter.mp hi with ⟨_, hPi⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hL), ?_⟩
          have h1 : P (r + i) := by
            have heq : q * L + r + i = q * L + (r + i) := by ring
            change P (q * L + r + i) at hPi
            rw [heq, hper_mul] at hPi; exact hPi
          have h2 : r + i = (r + i) / L * L + (r + i) % L := by
            have := Nat.div_add_mod (r + i) L; linarith
          rw [h2, hper_mul] at h1; exact h1
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
          have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
          change (r + i₁) % L = (r + i₂) % L at heq
          have hmod : i₁ ≡ i₂ [MOD L] := Nat.ModEq.add_left_cancel' r heq
          change i₁ % L = i₂ % L at hmod
          rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
        · intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hjR, hPj⟩
          have hjL := Finset.mem_range.mp hjR
          let i := (j + L - r % L) % L
          have hiL : i < L := Nat.mod_lt _ hL
          have hfi : f i = j := by
            dsimp [f, i]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hrl : r % L < L := Nat.mod_lt r hL
            have heq : r + (j + L - r % L) = (r / L + 1) * L + j := by
              have hr := Nat.div_add_mod r L
              rw [add_mul, one_mul, mul_comm (r / L) L]
              omega
            rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjL]
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiL, ?_⟩, hfi⟩
          change P (q * L + r + i)
          rw [show q * L + r + i = q * L + (r + i) by ring, hper_mul]
          have h2 : r + i = (r + i) / L * L + (r + i) % L := by
            have := Nat.div_add_mod (r + i) L; linarith
          rw [h2, hper_mul]
          change (r + i) % L = j at hfi
          rw [hfi]; exact hPj
      rw [htail]; ring
  set c := ((Finset.range L).filter P).card
  have hc_le : c ≤ L := (Finset.card_filter_le _ _).trans_eq (Finset.card_range L)
  have hbound : ∀ b : ℕ, 1 ≤ b →
      |(((Finset.range b).filter P).card : ℝ) / (b : ℝ) - (c : ℝ) / (L : ℝ)| ≤ (L : ℝ) / (b : ℝ) := by
    intro b hb
    have hdiv := Nat.div_add_mod b L
    have hmod := Nat.mod_lt b hL
    have hcard := hcard_split (b / L) (b % L)
    rw [show b / L * L + b % L = b by linarith [hdiv]] at hcard
    have hr_le : ((Finset.range (b % L)).filter P).card ≤ b % L :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hnum_eq : (((Finset.range b).filter P).card : ℝ) * (L : ℝ) - (c : ℝ) * (b : ℝ) =
        (((Finset.range (b % L)).filter P).card : ℝ) * (L : ℝ) - (c : ℝ) * ((b % L : ℕ) : ℝ) := by
      have hb_r : (b : ℝ) = ((b / L : ℕ) : ℝ) * (L : ℝ) + ((b % L : ℕ) : ℝ) := by
        exact_mod_cast (by linarith [hdiv] : b = b / L * L + b % L)
      have hc_r : (((Finset.range b).filter P).card : ℝ) =
          ((b / L : ℕ) : ℝ) * (c : ℝ) + (((Finset.range (b % L)).filter P).card : ℝ) := by
        exact_mod_cast hcard
      rw [hb_r, hc_r]; ring
    have hnum_abs : |(((Finset.range b).filter P).card : ℝ) * (L : ℝ) - (c : ℝ) * (b : ℝ)| ≤ (L : ℝ) ^ 2 := by
      rw [hnum_eq, abs_le]
      have h1 : (0 : ℝ) ≤ (((Finset.range (b % L)).filter P).card : ℝ) * (L : ℝ) := by positivity
      have h2 : (((Finset.range (b % L)).filter P).card : ℝ) * (L : ℝ) ≤ (L : ℝ) ^ 2 := by
        have : ((Finset.range (b % L)).filter P).card ≤ L := hr_le.trans hmod.le
        rw [sq]; exact_mod_cast Nat.mul_le_mul_right L this
      have h3 : (0 : ℝ) ≤ (c : ℝ) * ((b % L : ℕ) : ℝ) := by positivity
      have h4 : (c : ℝ) * ((b % L : ℕ) : ℝ) ≤ (L : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast Nat.mul_le_mul hc_le hmod.le
      constructor <;> linarith [h1, h2, h3, h4]
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    rw [div_sub_div _ _ hb_pos.ne' hL_pos.ne', abs_div, abs_of_pos (mul_pos hb_pos hL_pos),
      div_le_div_iff₀ (mul_pos hb_pos hL_pos) hb_pos]
    have habs_le : |(((Finset.range b).filter P).card : ℝ) * L - (b : ℝ) * c| ≤ (L : ℝ) ^ 2 := by
      rwa [mul_comm (b : ℝ) (c : ℝ)]
    nlinarith [habs_le, hL_pos]
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (⌈(L : ℝ) / ε⌉₊ + 1), fun b hb ↦ ?_⟩
  rw [Real.dist_eq]
  have hb1 : 1 ≤ b := (le_max_left _ _).trans hb
  have hb2 : (L : ℝ) / ε < (b : ℝ) := by
    have : ⌈(L : ℝ) / ε⌉₊ < b := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hb)
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast this)
  have hlt : (L : ℝ) / (b : ℝ) < ε := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hb1)]
    have := (div_lt_iff₀ hε).mp hb2; linarith
  exact (hbound b hb1).trans_lt hlt

open Classical in
/-- Explicit natural density of `targetSet m α`. -/
noncomputable def deltaVal (m : ℕ) (α : ℝ) : ℝ :=
  (((Finset.range (targetPeriod m α)).filter (fun n ↦ n ∈ targetSet m α)).card : ℝ) /
    (targetPeriod m α : ℝ)

open Classical in
private lemma partialDensity_eq_card_div (S : Set ℕ) (b : ℕ) :
    ((S ∩ Set.univ) ∩ Set.Iio b).ncard / (Set.univ ∩ Set.Iio b).ncard =
      (((Finset.range b).filter (fun n ↦ n ∈ S)).card : ℝ) / (b : ℝ) := by
  have hnum : (S ∩ Set.univ) ∩ Set.Iio b =
      (((Finset.range b).filter (fun n ↦ n ∈ S) : Finset ℕ) : Set ℕ) := by
    ext n; simp [Set.mem_Iio, Finset.mem_range, and_comm]
  have hden : (Set.univ ∩ Set.Iio b : Set ℕ) = ((Finset.range b : Finset ℕ) : Set ℕ) := by
    ext n; simp
  rw [hnum, hden, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]

lemma hasDensity_deltaVal (m : ℕ) (α : ℝ) :
    Tendsto (fun b : ℕ ↦
      (((targetSet m α ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) / ((Set.univ ∩ Set.Iio b).ncard : ℝ))
      atTop (𝓝 (deltaVal m α)) := by
  classical
  have h := tendsto_periodic_density (targetPeriod_pos m α) (P := fun n ↦ n ∈ targetSet m α)
    (targetSet_periodic_of_dvd fun _ hd ↦ dvd_targetPeriod hd)
  exact h.congr fun b ↦ (partialDensity_eq_card_div (targetSet m α) b).symm

lemma density_exists_proof (m : ℕ) (α : ℝ) :
    ∃ δ : ℝ, Tendsto (fun b : ℕ ↦
      (((targetSet m α ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) / ((Set.univ ∩ Set.Iio b).ncard : ℝ))
      atTop (𝓝 δ) :=
  ⟨deltaVal m α, hasDensity_deltaVal m α⟩

lemma deltaVal_nonneg (m : ℕ) (α : ℝ) : 0 ≤ deltaVal m α := by
  classical dsimp [deltaVal]; positivity

lemma deltaVal_le_one (m : ℕ) (α : ℝ) : deltaVal m α ≤ 1 := by
  dsimp [deltaVal]
  have hc := (@Finset.card_filter_le ℕ (Finset.range (targetPeriod m α))
    (fun n ↦ n ∈ targetSet m α) (Classical.decPred _)).trans_eq (Finset.card_range _)
  exact div_le_one_of_le₀ (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)

/-- Any common period `L ≥ 1` gives the same value of `deltaVal m α`. -/
lemma deltaVal_eq_of_period {m L : ℕ} {α : ℝ} (hL : 0 < L)
    (hdvd : ∀ d ∈ divisorSet m α, d ∣ L)
    [DecidablePred (fun n ↦ n ∈ targetSet m α)] :
    deltaVal m α =
      (((Finset.range L).filter (fun n ↦ n ∈ targetSet m α)).card : ℝ) / (L : ℝ) := by
  have h1 := tendsto_periodic_density (targetPeriod_pos m α) (P := fun n ↦ n ∈ targetSet m α)
    (targetSet_periodic_of_dvd fun _ hd ↦ dvd_targetPeriod hd)
  have h2 := tendsto_periodic_density hL (P := fun n ↦ n ∈ targetSet m α)
    (targetSet_periodic_of_dvd hdvd)
  have heq := tendsto_nhds_unique h1 h2
  dsimp [deltaVal]
  rw [← heq]
  congr 3
  ext n; simp

/-- Compare `deltaVal m α` above by any periodic superset with period `L ≥ 1`. -/
lemma deltaVal_le_of_periodic {m L : ℕ} {α : ℝ} (hL : 0 < L) {Q : ℕ → Prop} [DecidablePred Q]
    (hper : ∀ n, Q (n + L) ↔ Q n) (hsub : ∀ n, n ∈ targetSet m α → Q n) :
    deltaVal m α ≤ (((Finset.range L).filter Q).card : ℝ) / (L : ℝ) := by
  classical
  have h1 := tendsto_periodic_density (targetPeriod_pos m α) (P := fun n ↦ n ∈ targetSet m α)
    (targetSet_periodic_of_dvd fun _ hd ↦ dvd_targetPeriod hd)
  have h2 := tendsto_periodic_density hL hper
  exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun b ↦
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, hsub n (Finset.mem_filter.mp hn).2⟩))
      (Nat.cast_nonneg _))

/-- Compare `deltaVal m α` below by any periodic subset with period `L ≥ 1`. -/
lemma le_deltaVal_of_periodic {m L : ℕ} {α : ℝ} (hL : 0 < L) {Q : ℕ → Prop} [DecidablePred Q]
    (hper : ∀ n, Q (n + L) ↔ Q n) (hsub : ∀ n, Q n → n ∈ targetSet m α) :
    (((Finset.range L).filter Q).card : ℝ) / (L : ℝ) ≤ deltaVal m α := by
  classical
  have h1 := tendsto_periodic_density hL hper
  have h2 := tendsto_periodic_density (targetPeriod_pos m α) (P := fun n ↦ n ∈ targetSet m α)
    (targetSet_periodic_of_dvd fun _ hd ↦ dvd_targetPeriod hd)
  exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun b ↦
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, hsub n (Finset.mem_filter.mp hn).2⟩))
      (Nat.cast_nonneg _))

/-- Exact count of multiples of `d` in `Finset.range L` when `d ∣ L`. -/
lemma card_range_filter_dvd {d L : ℕ} (hd : 0 < d) (hdL : d ∣ L) :
    ((Finset.range L).filter (fun n ↦ d ∣ n)).card = L / d := by
  rcases hdL with ⟨q, rfl⟩
  rw [Nat.mul_div_cancel_left q hd]
  have hbij : (Finset.range (d * q)).filter (fun n ↦ d ∣ n) =
      (Finset.range q).image (fun k ↦ d * k) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hn, k, rfl⟩
      exact ⟨k, by nlinarith, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by nlinarith, k, rfl⟩
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd h),
    Finset.card_range]

/-- Union bound on periodic density of multiples of elements of `D`. -/
lemma card_range_exists_dvd_div_le {D : Finset ℕ} {L : ℕ} (hL : 0 < L)
    (hdvd : ∀ d ∈ D, 0 < d ∧ d ∣ L) :
    (((Finset.range L).filter (fun n ↦ ∃ d ∈ D, d ∣ n)).card : ℝ) / (L : ℝ) ≤
      ∑ d ∈ D, (1 : ℝ) / (d : ℝ) := by
  have hsub : (Finset.range L).filter (fun n ↦ ∃ d ∈ D, d ∣ n) ⊆
      D.biUnion (fun d ↦ (Finset.range L).filter (fun n ↦ d ∣ n)) := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hnR, d, hd, hdn⟩
    exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hnR, hdn⟩⟩
  have hcard : ((Finset.range L).filter (fun n ↦ ∃ d ∈ D, d ∣ n)).card ≤
      ∑ d ∈ D, L / d :=
    (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun d hd ↦ (card_range_filter_dvd (hdvd d hd).1 (hdvd d hd).2).le))
  calc (((Finset.range L).filter (fun n ↦ ∃ d ∈ D, d ∣ n)).card : ℝ) / (L : ℝ)
      ≤ (∑ d ∈ D, ((L / d : ℕ) : ℝ)) / (L : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
    _ = ∑ d ∈ D, ((L / d : ℕ) : ℝ) / (L : ℝ) := Finset.sum_div _ _ _
    _ = ∑ d ∈ D, (1 : ℝ) / (d : ℝ) := Finset.sum_congr rfl fun d hd ↦ by
        have hpos : (0 : ℝ) < d := Nat.cast_pos.mpr (hdvd d hd).1
        have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
        have hmul : ((L / d : ℕ) : ℝ) * (d : ℝ) = (L : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel (hdvd d hd).2
        field_simp [hpos.ne', hL_pos.ne']
        linarith

/-- Elementary harmonic sum upper bound `∑_{k=1}^K 1/k ≤ 1 + log K`. -/
lemma sum_Icc_inv_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ)) ≤ 1 + Real.log (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hlog : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have h := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h
      have heq : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- Proof of `Erdos697.erdos_697.variants.delta_lt`: `δ m α < (m ^ α + 1) / m`. -/
lemma delta_lt_proof (m : ℕ) (α : ℝ) (hm : 0 < m) :
    deltaVal m α < ((m : ℝ) ^ α + 1) / (m : ℝ) := by
  have hle_sum : deltaVal m α ≤ ∑ d ∈ divisorSet m α, (1 : ℝ) / (d : ℝ) := by
    have h1 := card_range_exists_dvd_div_le (D := divisorSet m α) (targetPeriod_pos m α)
      fun d hd ↦ ⟨divisorSet_pos hd, dvd_targetPeriod hd⟩
    simpa [deltaVal, mem_targetSet_iff] using h1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hempty : divisorSet m α = ∅
  · rw [hempty, Finset.sum_empty] at hle_sum
    have : 0 < ((m : ℝ) ^ α + 1) / (m : ℝ) :=
      div_pos (by linarith [Real.rpow_pos_of_pos hm_pos α]) hm_pos
    linarith
  · -- Embed `divisorSet m α` into `Icc 1 ⌊exp(m^α)⌋₊` via `d ↦ d / m`
    have hsub_K : (divisorSet m α).image (fun d ↦ d / m) ⊆ Finset.Icc 1 ⌊Real.exp ((m : ℝ) ^ α)⌋₊ := by
      intro k hk
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
      rcases mem_divisorSet_iff.mp hd with ⟨hmod, h1, h2⟩
      have hd1 : 1 < d := by exact_mod_cast h1
      have hdm : 1 ≤ d / m := by
        have h1m := Nat.div_add_mod d m
        have hmod_val : d % m = 1 % m := hmod
        by_contra h0
        have hzero : d / m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hzero, mul_zero, zero_add, hmod_val] at h1m
        linarith [h1m, Nat.mod_le 1 m, hd1]
      have hk_le : (d / m : ℕ) ≤ ⌊Real.exp ((m : ℝ) ^ α)⌋₊ := Nat.le_floor (by
        have : (d / m : ℕ) ≤ d := Nat.div_le_self d m
        exact (Nat.cast_le.mpr this).trans h2.le)
      exact Finset.mem_Icc.mpr ⟨hdm, hk_le⟩
    have hinj : Set.InjOn (fun d ↦ d / m) (divisorSet m α : Set ℕ) := by
      intro d₁ h₁ d₂ h₂ heq
      have m₁ : d₁ % m = 1 % m := (mem_divisorSet_iff.mp h₁).1
      have m₂ : d₂ % m = 1 % m := (mem_divisorSet_iff.mp h₂).1
      have e₁ := Nat.div_add_mod d₁ m
      have e₂ := Nat.div_add_mod d₂ m
      dsimp at heq; rw [heq, m₁] at e₁; linarith [e₁, e₂, m₂]
    have hK_fl : 1 ≤ ⌊Real.exp ((m : ℝ) ^ α)⌋₊ := by
      obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      exact (Finset.mem_Icc.mp (hsub_K (Finset.mem_image_of_mem _ hd))).1.trans
        (Finset.mem_Icc.mp (hsub_K (Finset.mem_image_of_mem _ hd))).2
    by_cases hm1 : m = 1
    · subst hm1
      have h1 := deltaVal_le_one 1 α
      simp only [Nat.cast_one, Real.one_rpow, div_one]
      linarith
    · have hstrict : ∑ d ∈ divisorSet m α, (1 : ℝ) / (d : ℝ) <
          ∑ d ∈ divisorSet m α, (1 : ℝ) / ((m : ℝ) * ((d / m : ℕ) : ℝ)) := by
        have hlt_d : ∀ d ∈ divisorSet m α, (1 : ℝ) / (d : ℝ) < (1 : ℝ) / ((m : ℝ) * ((d / m : ℕ) : ℝ)) := by
          intro d hd
          have hmod : d % m = 1 := by
            have h := (mem_divisorSet_iff.mp hd).1
            change d % m = 1 % m at h
            rw [h, Nat.mod_eq_of_lt (by omega)]
          have hk_pos : 1 ≤ d / m := (Finset.mem_Icc.mp (hsub_K (Finset.mem_image_of_mem _ hd))).1
          have hdm := Nat.div_add_mod d m
          exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast (by omega : m * (d / m) < d))
        exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hempty) hlt_d
      calc deltaVal m α
          ≤ ∑ d ∈ divisorSet m α, (1 : ℝ) / (d : ℝ) := hle_sum
        _ < ∑ d ∈ divisorSet m α, (1 : ℝ) / ((m : ℝ) * ((d / m : ℕ) : ℝ)) := hstrict
        _ = (1 / (m : ℝ)) * ∑ k ∈ (divisorSet m α).image (fun d ↦ d / m), (1 : ℝ) / (k : ℝ) := by
            rw [Finset.sum_image hinj, Finset.mul_sum]
            exact Finset.sum_congr rfl fun d _ ↦ by ring
        _ ≤ (1 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 ⌊Real.exp ((m : ℝ) ^ α)⌋₊, (1 : ℝ) / (k : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_K fun _ _ _ ↦ by positivity)
              (by positivity)
        _ ≤ (1 / (m : ℝ)) * (1 + Real.log (⌊Real.exp ((m : ℝ) ^ α)⌋₊ : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log hK_fl) (by positivity)
        _ ≤ (1 / (m : ℝ)) * (1 + Real.log (Real.exp ((m : ℝ) ^ α))) :=
            mul_le_mul_of_nonneg_left
              (add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hK_fl)
                (Nat.floor_le (Real.exp_pos _).le)) 1)
              (by positivity)
        _ = ((m : ℝ) ^ α + 1) / (m : ℝ) := by rw [Real.log_exp]; ring

/-! ### 2. Exact CRT prime-divisibility distribution and Chebyshev tail bound -/

/-- Exact count in `range (∏ p ∈ S, p)` of `n` divisible by precisely the primes in `P ⊆ S`. -/
lemma card_primeEvent_aux {S P : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hPS : P ⊆ S) :
    ((Finset.range (∏ p ∈ S, p)).filter (fun n ↦ ∀ p ∈ S, p ∣ n ↔ p ∈ P)).card =
      ∏ p ∈ S, (if p ∈ P then 1 else p - 1) := by
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | @insert q T hq ih =>
    have hq_pr : q.Prime := hS q (Finset.mem_insert_self q T)
    have hT_pr : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have hcop : q.Coprime (∏ p ∈ T, p) := Nat.Coprime.prod_right fun p hp ↦
      (Nat.coprime_primes hq_pr (hT_pr p hp)).mpr fun h ↦ hq (h ▸ hp)
    set M := ∏ p ∈ T, p
    have hM_pos : 0 < M := Finset.prod_pos fun p hp ↦ (hT_pr p hp).pos
    have hP'_sub : P.erase q ⊆ T := fun p hp ↦ by
      have hp' := hPS (Finset.mem_of_mem_erase hp)
      rcases Finset.mem_insert.mp hp' with rfl | h
      · exact absurd rfl (Finset.ne_of_mem_erase hp)
      · exact h
    have hih := ih hT_pr hP'_sub
    let A := (Finset.range q).filter (fun a ↦ (q ∣ a) ↔ (q ∈ P))
    let B := (Finset.range M).filter (fun b ↦ ∀ p ∈ T, p ∣ b ↔ p ∈ P.erase q)
    have hcard_A : A.card = if q ∈ P then 1 else q - 1 := by
      split_ifs with hqP
      · have hA : A = {0} := by
          ext a; simp only [A, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hqP,
            iff_true]
          exact ⟨fun ⟨ha, hd⟩ ↦ Nat.eq_zero_of_dvd_of_lt hd ha, fun h ↦ ⟨h ▸ hq_pr.pos, h ▸ dvd_zero q⟩⟩
        rw [hA, Finset.card_singleton]
      · have hA : A = Finset.Ioo 0 q := by
          ext a; simp only [A, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo, hqP, iff_false]
          exact ⟨fun ⟨ha, hnd⟩ ↦ ⟨Nat.pos_of_ne_zero (fun h0 ↦ hnd (h0 ▸ dvd_zero q)), ha⟩,
            fun ⟨hpos, ha⟩ ↦ ⟨ha, Nat.not_dvd_of_pos_of_lt hpos ha⟩⟩
        rw [hA, Nat.card_Ioo]; omega
    have hprod_eq : ∏ p ∈ insert q T, (if p ∈ P then 1 else p - 1) =
        (if q ∈ P then 1 else q - 1) * ∏ p ∈ T, (if p ∈ P.erase q then 1 else p - 1) := by
      rw [Finset.prod_insert hq]
      congr 1; refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hne : p ≠ q := fun h ↦ hq (h ▸ hp)
      simp [hne]
    rw [Finset.prod_insert hq, hprod_eq, ← hcard_A, ← hih, ← Finset.card_product]
    refine Finset.card_bij (fun n _ ↦ (n % q, n % M)) ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨_, hcond⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt n hq_pr.pos), ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hM_pos), fun p hp ↦ ?_⟩⟩
      · rw [Nat.dvd_mod_iff (dvd_refl q)]; exact hcond q (Finset.mem_insert_self q T)
      · have hne : p ≠ q := fun h ↦ hq (h ▸ hp)
        dsimp only
        rw [Nat.dvd_mod_iff (Finset.dvd_prod_of_mem (fun x ↦ x) hp)]
        simpa [hne] using hcond p (Finset.mem_insert_of_mem hp)
    · intro n₁ h₁ n₂ h₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
      have hm1 : n₁ ≡ n₂ [MOD q] := congrArg Prod.fst heq
      have hm2 : n₁ ≡ n₂ [MOD M] := congrArg Prod.snd heq
      have hm : n₁ ≡ n₂ [MOD q * M] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
      change n₁ % (q * M) = n₂ % (q * M) at hm
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
    · rintro ⟨a, b⟩ hab
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      let crt := Nat.chineseRemainder hcop a b
      have hlt : crt.val < q * M := by
        have hpos : 0 < q * M := Nat.mul_pos hq_pr.pos hM_pos
        exact (Nat.chineseRemainder_lt_mul hcop a b hq_pr.ne_zero hM_pos.ne')
      have hmod_a : crt.val % q = a := by
        have := crt.property.1; change crt.val % q = a % q at this
        rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)] at this
      have hmod_b : crt.val % M = b := by
        have := crt.property.2; change crt.val % M = b % M at this
        rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)] at this
      refine ⟨crt.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, fun p hp ↦ ?_⟩,
        Prod.ext hmod_a hmod_b⟩
      rcases Finset.mem_insert.mp hp with hpq | hpT
      · subst hpq; rw [← Nat.dvd_mod_iff (dvd_refl p), hmod_a]; exact (Finset.mem_filter.mp ha).2
      · have hne : p ≠ q := fun h ↦ hq (h ▸ hpT)
        rw [← Nat.dvd_mod_iff (Finset.dvd_prod_of_mem (fun x ↦ x) hpT), hmod_b]
        simpa [hne] using (Finset.mem_filter.mp hb).2 p hpT

/-- Probability weight of subset `P ⊆ S` under independent prime divisibility events. -/
noncomputable def primeProb (S P : Finset ℕ) : ℝ :=
  (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))) * ∏ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1)

lemma primeProb_nonneg_of_subset {S P : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hPS : P ⊆ S) :
    0 ≤ primeProb S P := by
  refine mul_nonneg (Finset.prod_nonneg fun p hp ↦ ?_) (Finset.prod_nonneg fun p hp ↦ ?_)
  · have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hS p hp).two_le
    linarith [(div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith : (1 : ℝ) ≤ p)]
  · have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hS p (hPS hp)).two_le
    exact div_nonneg zero_le_one (by linarith)

lemma card_primeEvent_div_eq_primeProb {S P : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hPS : P ⊆ S) :
    (((Finset.range (∏ p ∈ S, p)).filter (fun n ↦ ∀ p ∈ S, p ∣ n ↔ p ∈ P)).card : ℝ) /
      ((∏ p ∈ S, p : ℕ) : ℝ) = primeProb S P := by
  rw [card_primeEvent_aux hS hPS, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  dsimp [primeProb]
  have hsplit : ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) * (if p ∈ P then 1 / ((p : ℝ) - 1) else 1) =
      (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))) * ∏ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) := by
    rw [Finset.prod_mul_distrib]; congr 1
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hPS]
  rw [← hsplit]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hS p hp).two_le
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  split_ifs with hpP
  · simp only [Nat.cast_one]; field_simp [hp1, hp0]
  · rw [Nat.cast_sub (hS p hp).pos, Nat.cast_one, mul_one]; field_simp [hp0]

/-- Product-Bernoulli expectation formula for `primeProb`. -/
lemma primeProb_sum_eq_prod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (g : ℕ → ℝ) :
    ∑ P ∈ S.powerset, primeProb S P * (∏ p ∈ P, g p) =
      ∏ p ∈ S, ((1 - (1 : ℝ) / (p : ℝ)) + (1 : ℝ) / (p : ℝ) * g p) := by
  have hstep : ∑ P ∈ S.powerset, (∏ p ∈ P, (g p / ((p : ℝ) - 1))) =
      ∏ p ∈ S, (1 + g p / ((p : ℝ) - 1)) := by
    rw [Finset.prod_one_add]
  calc ∑ P ∈ S.powerset, primeProb S P * (∏ p ∈ P, g p)
      = (∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))) *
          ∑ P ∈ S.powerset, ∏ p ∈ P, (g p / ((p : ℝ) - 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun P _ ↦ ?_
        dsimp [primeProb]; rw [mul_assoc, ← Finset.prod_mul_distrib]
        congr 1; exact Finset.prod_congr rfl fun p _ ↦ by ring
    _ = ∏ p ∈ S, ((1 - (1 : ℝ) / (p : ℝ)) * (1 + g p / ((p : ℝ) - 1))) := by
        rw [hstep, ← Finset.prod_mul_distrib]
    _ = ∏ p ∈ S, ((1 - (1 : ℝ) / (p : ℝ)) + (1 : ℝ) / (p : ℝ) * g p) :=
        Finset.prod_congr rfl fun p hp ↦ by
          have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hS p hp).two_le
          have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
          have h0 : (p : ℝ) ≠ 0 := by linarith
          field_simp [h1, h0]

lemma sum_primeProb_eq_one {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∑ P ∈ S.powerset, primeProb S P = 1 := by
  have := primeProb_sum_eq_prod hS (fun _ ↦ 1)
  simpa using this

/-- Alternative recursive identity for `primeProb` expectations:
`∑_{P ⊆ S} primeProb S P * F P`. -/
lemma primeProb_expect_insert {q : ℕ} {T : Finset ℕ} (hq : q ∉ T)
    (hq_pr : q.Prime) (F : Finset ℕ → ℝ) :
    ∑ P ∈ (insert q T).powerset, primeProb (insert q T) P * F P =
      (1 - (1 : ℝ) / (q : ℝ)) * (∑ P ∈ T.powerset, primeProb T P * F P) +
      ((1 : ℝ) / (q : ℝ)) * (∑ P ∈ T.powerset, primeProb T P * F (insert q P)) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · have hq2 : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq_pr.two_le
    have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    rw [Finset.sum_image (fun P₁ h₁ P₂ h₂ heq ↦ by
      have hn1 : q ∉ P₁ := fun h ↦ hq (Finset.mem_powerset.mp h₁ h)
      have hn2 : q ∉ P₂ := fun h ↦ hq (Finset.mem_powerset.mp h₂ h)
      simpa [hn1, hn2] using congrArg (fun s ↦ s.erase q) heq)]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun P _ ↦ ?_
      dsimp [primeProb]; rw [Finset.prod_insert hq]; ring
    · refine Finset.sum_congr rfl fun P hP ↦ ?_
      have hqP : q ∉ P := fun h ↦ hq (Finset.mem_powerset.mp hP h)
      dsimp [primeProb]; rw [Finset.prod_insert hq, Finset.prod_insert hqP]
      have hf : (1 - (1 : ℝ) / (q : ℝ)) * (1 / ((q : ℝ) - 1)) = 1 / (q : ℝ) := by
        field_simp [hq1, hq0]
      calc (1 - 1 / (q : ℝ)) * (∏ p ∈ T, (1 - 1 / (p : ℝ))) *
              (1 / ((q : ℝ) - 1) * ∏ p ∈ P, 1 / ((p : ℝ) - 1)) * F (insert q P)
          = ((1 - 1 / (q : ℝ)) * (1 / ((q : ℝ) - 1))) *
              ((∏ p ∈ T, (1 - 1 / (p : ℝ))) * (∏ p ∈ P, 1 / ((p : ℝ) - 1)) * F (insert q P)) := by ring
        _ = 1 / (q : ℝ) * ((∏ p ∈ T, (1 - 1 / (p : ℝ))) * (∏ p ∈ P, 1 / ((p : ℝ) - 1)) * F (insert q P)) := by rw [hf]
  · refine Finset.disjoint_left.mpr fun P h1 h2 ↦ ?_
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp h2
    exact hq (Finset.mem_powerset.mp h1 (Finset.mem_insert_self q Q))

/-- Mean of `P.card` under `primeProb S`. -/
lemma sum_primeProb_card {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∑ P ∈ S.powerset, primeProb S P * (P.card : ℝ) = ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [primeProb]
  | @insert q T hq ih =>
    have hq_pr := hS q (Finset.mem_insert_self q T)
    have hT_pr : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    rw [primeProb_expect_insert hq hq_pr (fun P ↦ (P.card : ℝ)), Finset.sum_insert hq]
    have hshift : ∑ P ∈ T.powerset, primeProb T P * ((insert q P).card : ℝ) =
        (∑ P ∈ T.powerset, primeProb T P * (P.card : ℝ)) + 1 := by
      calc _ = ∑ P ∈ T.powerset, (primeProb T P * (P.card : ℝ) + primeProb T P) :=
            Finset.sum_congr rfl fun P hP ↦ by
              rw [Finset.card_insert_of_notMem (fun h ↦ hq (Finset.mem_powerset.mp hP h))]
              push_cast; ring
        _ = (∑ P ∈ T.powerset, primeProb T P * (P.card : ℝ)) + ∑ P ∈ T.powerset, primeProb T P :=
            Finset.sum_add_distrib
        _ = _ := by rw [sum_primeProb_eq_one hT_pr]
    rw [hshift, ih hT_pr]; ring

/-- Variance bound `∑ primeProb S P * (|P| - μ)^2 ≤ μ`. -/
lemma sum_primeProb_variance_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∑ P ∈ S.powerset, primeProb S P * ((P.card : ℝ) - ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ 2 ≤
      ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [primeProb]
  | @insert q T hq ih =>
    have hq_pr := hS q (Finset.mem_insert_self q T)
    have hT_pr : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    set μ := ∑ p ∈ T, (1 : ℝ) / (p : ℝ)
    set w : ℝ := 1 / (q : ℝ)
    rw [primeProb_expect_insert hq hq_pr
      (fun P ↦ ((P.card : ℝ) - ∑ p ∈ insert q T, (1 : ℝ) / (p : ℝ)) ^ 2), Finset.sum_insert hq]
    have h0 : ∑ P ∈ T.powerset, primeProb T P * ((P.card : ℝ) - (w + μ)) ^ 2 =
        (∑ P ∈ T.powerset, primeProb T P * ((P.card : ℝ) - μ) ^ 2) + w ^ 2 := by
      have h1 : ∀ P ∈ T.powerset,
          primeProb T P * ((P.card : ℝ) - (w + μ)) ^ 2 =
          primeProb T P * ((P.card : ℝ) - μ) ^ 2 -
          2 * w * (primeProb T P * (P.card : ℝ) - μ * primeProb T P) +
          w ^ 2 * primeProb T P := fun P _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_primeProb_card hT_pr, sum_primeProb_eq_one hT_pr]
      ring
    have h1 : ∑ P ∈ T.powerset, primeProb T P * (((insert q P).card : ℝ) - (w + μ)) ^ 2 =
        (∑ P ∈ T.powerset, primeProb T P * ((P.card : ℝ) - μ) ^ 2) + (1 - w) ^ 2 := by
      have ha : ∀ P ∈ T.powerset,
          primeProb T P * (((insert q P).card : ℝ) - (w + μ)) ^ 2 =
          primeProb T P * ((P.card : ℝ) - μ) ^ 2 +
          2 * (1 - w) * (primeProb T P * (P.card : ℝ) - μ * primeProb T P) +
          (1 - w) ^ 2 * primeProb T P := fun P hP ↦ by
        rw [Finset.card_insert_of_notMem (fun h ↦ hq (Finset.mem_powerset.mp hP h))]
        push_cast; ring
      rw [Finset.sum_congr rfl ha, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_primeProb_card hT_pr, sum_primeProb_eq_one hT_pr]
      ring
    rw [h0, h1]
    have hw_nn : 0 ≤ w := by dsimp [w]; positivity
    have hvar_eq : (1 - w) * w ^ 2 + w * (1 - w) ^ 2 = w * (1 - w) := by ring
    nlinarith [ih hT_pr, hvar_eq, sq_nonneg w]

/-- Chebyshev tail bound for `P.card` under `primeProb S`. -/
lemma primeProb_card_tail_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {t : ℝ} (ht : 0 < t) :
    ∑ P ∈ S.powerset.filter (fun P ↦ t ≤ |(P.card : ℝ) - ∑ p ∈ S, (1 : ℝ) / (p : ℝ)|),
      primeProb S P ≤ (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) / t ^ 2 := by
  set μ := ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
  have h1 : t ^ 2 * ∑ P ∈ S.powerset.filter (fun P ↦ t ≤ |(P.card : ℝ) - μ|), primeProb S P ≤
      ∑ P ∈ S.powerset.filter (fun P ↦ t ≤ |(P.card : ℝ) - μ|),
        primeProb S P * ((P.card : ℝ) - μ) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun P hP ↦ ?_
    have hprob := primeProb_nonneg_of_subset hS (Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1)
    have hsq : t ^ 2 ≤ ((P.card : ℝ) - μ) ^ 2 := by
      have := pow_le_pow_left₀ ht.le (Finset.mem_filter.mp hP).2 2
      rwa [sq_abs] at this
    nlinarith
  have h2 : ∑ P ∈ S.powerset.filter (fun P ↦ t ≤ |(P.card : ℝ) - μ|),
        primeProb S P * ((P.card : ℝ) - μ) ^ 2 ≤
      ∑ P ∈ S.powerset, primeProb S P * ((P.card : ℝ) - μ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ ↦
      mul_nonneg (primeProb_nonneg_of_subset hS (Finset.mem_powerset.mp hP)) (sq_nonneg _)
  rw [le_div_iff₀ (pow_pos ht 2)]
  linarith [h1, h2, sum_primeProb_variance_le hS]

/-! ### 3. Elementary symmetric sum `elemSym` sandwich -/

/-- Weighted `r`-th elementary symmetric sum `∑_{U ⊆ T, |U| = r} ∏_{p ∈ U} w p`. -/
def elemSym (w : ℕ → ℝ) (T : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ U ∈ T.powersetCard r, ∏ p ∈ U, w p

lemma elemSym_nonneg {w : ℕ → ℝ} {T : Finset ℕ} (hw : ∀ p ∈ T, 0 ≤ w p) (r : ℕ) :
    0 ≤ elemSym w T r :=
  Finset.sum_nonneg fun _U hU ↦
    Finset.prod_nonneg fun p hp ↦ hw p ((Finset.mem_powersetCard.mp hU).1 hp)

lemma elemSym_zero (w : ℕ → ℝ) (T : Finset ℕ) : elemSym w T 0 = 1 := by
  simp [elemSym]

lemma elemSym_mono_subset {w : ℕ → ℝ} {T₁ T₂ : Finset ℕ} (hsub : T₁ ⊆ T₂)
    (hw : ∀ p ∈ T₂, 0 ≤ w p) (r : ℕ) : elemSym w T₁ r ≤ elemSym w T₂ r :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.powersetCard_mono hsub) fun _U hU _ ↦
    Finset.prod_nonneg fun p hp ↦ hw p ((Finset.mem_powersetCard.mp hU).1 hp)

lemma elemSym_one (w : ℕ → ℝ) (T : Finset ℕ) : elemSym w T 1 = ∑ p ∈ T, w p := by
  simp [elemSym, Finset.powersetCard_one]

/-- Split `elemSym w T (r + 1)` by membership of `p ∈ T`. -/
lemma elemSym_eq_erase_add {w : ℕ → ℝ} {T : Finset ℕ} {p : ℕ} (hp : p ∈ T) (r : ℕ) :
    elemSym w T (r + 1) = elemSym w (T.erase p) (r + 1) + w p * elemSym w (T.erase p) r := by
  dsimp [elemSym]
  have hsplit : T.powersetCard (r + 1) =
      (T.erase p).powersetCard (r + 1) ∪ ((T.erase p).powersetCard r).image (insert p) := by
    ext U
    simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hUT, hcard⟩
      by_cases hpU : p ∈ U
      · refine Or.inr ⟨U.erase p, ⟨Finset.erase_subset_erase p hUT, ?_⟩,
          Finset.insert_erase hpU⟩
        rw [Finset.card_erase_of_mem hpU, hcard]; omega
      · exact Or.inl ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hpU (h ▸ hx), hUT hx⟩, hcard⟩
    · rintro (⟨hUT, hcard⟩ | ⟨V, ⟨hVT, hcard⟩, rfl⟩)
      · exact ⟨hUT.trans (Finset.erase_subset p T), hcard⟩
      · have hpV : p ∉ V := fun h ↦ (Finset.mem_erase.mp (hVT h)).1 rfl
        exact ⟨Finset.insert_subset hp (hVT.trans (Finset.erase_subset p T)),
          by rw [Finset.card_insert_of_notMem hpV, hcard]⟩
  have hdisj : Disjoint ((T.erase p).powersetCard (r + 1))
      (((T.erase p).powersetCard r).image (insert p)) := by
    refine Finset.disjoint_left.mpr fun U h1 h2 ↦ ?_
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp h2
    exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp h1).1 (Finset.mem_insert_self p V))).1 rfl
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  rw [Finset.sum_image (fun V₁ h₁ V₂ h₂ heq ↦ by
    have hn1 : p ∉ V₁ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp h₁).1 h)).1 rfl
    have hn2 : p ∉ V₂ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp h₂).1 h)).1 rfl
    simpa [hn1, hn2] using congrArg (fun s ↦ s.erase p) heq), Finset.mul_sum]
  refine Finset.sum_congr rfl fun V hV ↦ ?_
  have hpV : p ∉ V := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hV).1 h)).1 rfl
  rw [Finset.prod_insert hpV]

/-- Exact derivative identity `(r + 1) * e_{r+1}(T) = ∑_{p ∈ T} w p * e_r(T.erase p)`. -/
lemma elemSym_mul_succ (w : ℕ → ℝ) (T : Finset ℕ) (r : ℕ) :
    ((r + 1 : ℕ) : ℝ) * elemSym w T (r + 1) = ∑ p ∈ T, w p * elemSym w (T.erase p) r := by
  have hlhs : ((r + 1 : ℕ) : ℝ) * elemSym w T (r + 1) =
      ∑ U ∈ T.powersetCard (r + 1), ∑ p ∈ U, ∏ q ∈ U, w q := by
    dsimp [elemSym]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hU).2, nsmul_eq_mul]
  rw [hlhs]
  have h1 : ∑ U ∈ T.powersetCard (r + 1), ∑ p ∈ U, ∏ q ∈ U, w q =
      ∑ U ∈ T.powersetCard (r + 1), ∑ p ∈ T, if p ∈ U then ∏ q ∈ U, w q else 0 := by
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hU).1]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.sum_filter]
  dsimp [elemSym]
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun V _ ↦ insert p V) ?_ ?_ ?_ ?_
  · intro V hV
    rcases Finset.mem_powersetCard.mp hV with ⟨hVT, hcard⟩
    have hpV : p ∉ V := fun h ↦ (Finset.mem_erase.mp (hVT h)).1 rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hp (hVT.trans (Finset.erase_subset p T)),
        by rw [Finset.card_insert_of_notMem hpV, hcard]⟩, Finset.mem_insert_self p V⟩
  · intro V₁ h₁ V₂ h₂ heq
    have hn1 : p ∉ V₁ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp h₁).1 h)).1 rfl
    have hn2 : p ∉ V₂ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp h₂).1 h)).1 rfl
    simpa [hn1, hn2] using congrArg (fun s ↦ s.erase p) heq
  · intro U hU
    rcases Finset.mem_filter.mp hU with ⟨hUp, hpU⟩
    rcases Finset.mem_powersetCard.mp hUp with ⟨hUT, hcard⟩
    refine ⟨U.erase p, Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase p hUT, ?_⟩,
      Finset.insert_erase hpU⟩
    rw [Finset.card_erase_of_mem hpU, hcard]; omega
  · intro V hV
    have hpV : p ∉ V := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hV).1 h)).1 rfl
    rw [Finset.prod_insert hpV]

/-- Upper bound `elemSym w T r ≤ (∑_{p ∈ T} w p)^r / r!`. -/
lemma elemSym_le_pow_div_factorial {w : ℕ → ℝ} {T : Finset ℕ} (hw : ∀ p ∈ T, 0 ≤ w p) (r : ℕ) :
    elemSym w T r ≤ (∑ p ∈ T, w p) ^ r / (r.factorial : ℝ) := by
  induction r generalizing T with
  | zero => simp [elemSym_zero]
  | succ r ih =>
    have hr1 : (0 : ℝ) < (r + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hfac : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hmul : ((r + 1 : ℕ) : ℝ) * elemSym w T (r + 1) ≤
        (∑ p ∈ T, w p) ^ (r + 1) / (r.factorial : ℝ) := by
      rw [elemSym_mul_succ]
      calc ∑ p ∈ T, w p * elemSym w (T.erase p) r
          ≤ ∑ p ∈ T, w p * ((∑ q ∈ T.erase p, w q) ^ r / (r.factorial : ℝ)) :=
            Finset.sum_le_sum fun p hp ↦
              mul_le_mul_of_nonneg_left (ih fun q hq ↦ hw q (Finset.mem_of_mem_erase hq)) (hw p hp)
        _ ≤ ∑ p ∈ T, w p * ((∑ q ∈ T, w q) ^ r / (r.factorial : ℝ)) :=
            Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (Finset.sum_nonneg fun q hq ↦ hw q (Finset.mem_of_mem_erase hq))
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p T)
                    fun q hq _ ↦ hw q hq) r)
                hfac.le) (hw p hp)
        _ = (∑ p ∈ T, w p) ^ (r + 1) / (r.factorial : ℝ) := by
            rw [← Finset.sum_mul, pow_succ']; ring
    rw [le_div_iff₀ (mul_pos hr1 hfac)]
    have := (le_div_iff₀ hfac).mp hmul
    nlinarith

/-- Lower bound `W^r / r! - (if 2 ≤ r then (S₂ / 2) * W^(r-2) / (r-2)! else 0) ≤ elemSym w T r`. -/
lemma pow_div_factorial_sub_le_elemSym {w : ℕ → ℝ} {T : Finset ℕ} (hw : ∀ p ∈ T, 0 ≤ w p) (r : ℕ) :
    (∑ p ∈ T, w p) ^ r / (r.factorial : ℝ) -
      (if 2 ≤ r then
        ((∑ p ∈ T, (w p) ^ 2) / 2) * (∑ p ∈ T, w p) ^ (r - 2) / ((r - 2).factorial : ℝ)
      else 0) ≤ elemSym w T r := by
  set W := ∑ p ∈ T, w p
  set S2 := ∑ p ∈ T, (w p) ^ 2
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hw
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun p _ ↦ sq_nonneg (w p)
  induction r with
  | zero => simp [elemSym_zero]
  | succ r ih =>
    cases r with
    | zero => simp [elemSym_one, W]
    | succ r =>
      have hr2 : (0 : ℝ) < (r + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hsub : ∀ p ∈ T,
          elemSym w T (r + 1) - w p * elemSym w (T.erase p) r = elemSym w (T.erase p) (r + 1) :=
        fun p hp ↦ by linarith [elemSym_eq_erase_add hp r (w := w)]
      have hmul_eq : ((r + 2 : ℕ) : ℝ) * elemSym w T (r + 2) =
          W * elemSym w T (r + 1) - ∑ p ∈ T, (w p) ^ 2 * elemSym w (T.erase p) r := by
        have h := elemSym_mul_succ w T (r + 1)
        calc ((r + 2 : ℕ) : ℝ) * elemSym w T (r + 2)
            = ∑ p ∈ T, w p * elemSym w (T.erase p) (r + 1) := h
          _ = ∑ p ∈ T, (w p * elemSym w T (r + 1) - (w p) ^ 2 * elemSym w (T.erase p) r) :=
              Finset.sum_congr rfl fun p hp ↦ by rw [← hsub p hp]; ring
          _ = W * elemSym w T (r + 1) - ∑ p ∈ T, (w p) ^ 2 * elemSym w (T.erase p) r := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hterm2 : ∑ p ∈ T, (w p) ^ 2 * elemSym w (T.erase p) r ≤
          S2 * (W ^ r / (r.factorial : ℝ)) := by
        calc ∑ p ∈ T, (w p) ^ 2 * elemSym w (T.erase p) r
            ≤ ∑ p ∈ T, (w p) ^ 2 * (W ^ r / (r.factorial : ℝ)) :=
              Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
                ((elemSym_mono_subset (Finset.erase_subset p T) hw r).trans
                  (elemSym_le_pow_div_factorial hw r)) (sq_nonneg _)
          _ = S2 * (W ^ r / (r.factorial : ℝ)) := by rw [← Finset.sum_mul]
      have hstep : W * (W ^ (r + 1) / ((r + 1).factorial : ℝ) -
            (if 2 ≤ r + 1 then (S2 / 2) * W ^ (r + 1 - 2) / ((r + 1 - 2).factorial : ℝ) else 0)) -
          S2 * (W ^ r / (r.factorial : ℝ)) ≤ ((r + 2 : ℕ) : ℝ) * elemSym w T (r + 2) := by
        rw [hmul_eq]; nlinarith [ih, hW_nn, hterm2]
      have hlhs_eq : W * (W ^ (r + 1) / ((r + 1).factorial : ℝ) -
            (if 2 ≤ r + 1 then (S2 / 2) * W ^ (r + 1 - 2) / ((r + 1 - 2).factorial : ℝ) else 0)) -
          S2 * (W ^ r / (r.factorial : ℝ)) =
          ((r + 2 : ℕ) : ℝ) * (W ^ (r + 2) / ((r + 2).factorial : ℝ) -
            (S2 / 2) * W ^ r / (r.factorial : ℝ)) := by
        cases r with
        | zero =>
          simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte, sub_zero, Nat.factorial_zero,
            Nat.factorial_succ, Nat.cast_one, Nat.cast_mul, pow_zero]
          ring
        | succ r' =>
          have h2 : 2 ≤ r' + 2 := by omega
          simp only [h2, ↓reduceIte, show r' + 1 + 1 - 2 = r' by omega]
          have hf0 : (r'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hf1 : ((r' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hf2 : ((r' + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hf3 : ((r' + 3 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [show (r' + 1 + 2 : ℕ) = r' + 3 by omega,
            show (r' + 1 + 1 : ℕ) = r' + 2 by omega,
            Nat.factorial_succ (r' + 2), Nat.factorial_succ (r' + 1), Nat.factorial_succ r']
          push_cast
          field_simp [hf0, hf1, hf2, hf3]
          ring
      simp only [show 2 ≤ r + 2 by omega, ↓reduceIte, show r + 2 - 2 = r by omega]
      rw [hlhs_eq] at hstep
      exact le_of_mul_le_mul_left hstep hr2

/-! ### 4. Mertens helpers and Siegel–Walfisz reciprocal prime sums in APs -/

/-- `∑_{p ≤ x} 1 / p` satisfies Mertens' second theorem with an explicit `O(1 / log x)` error. -/
lemma exists_mertens_second :
    ∃ B : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ) - Real.log (Real.log x) - B| ≤
        2 * (Real.log 4 + 4) / Real.log x :=
  Chebyshev.exists_abs_sum_primesLE_one_div_sub_log_log_sub_le

/-- Finite prime tail bound `∑_{p ∈ Ioc a b, p.Prime} 1 / p^2 ≤ 4 / a` for `a > 0`. -/
lemma sum_primes_Ioc_inv_sq_le {a b : ℕ} (ha : 0 < a) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 4 / (a : ℝ) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  calc ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2
      = ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
          (if p.Prime ∧ (a : ℝ) < (p : ℝ) then ((p : ℝ) ^ 2)⁻¹ else 0) :=
        Finset.sum_congr rfl fun p hp ↦ by
          rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
          have hgt : (a : ℝ) < (p : ℝ) := Nat.cast_lt.mpr (Finset.mem_Ioc.mp hI).1
          simp [hpr, hgt, one_div]
    _ ≤ ∑' n : ℕ, (if n.Prime ∧ (a : ℝ) < (n : ℝ) then ((n : ℝ) ^ 2)⁻¹ else 0) :=
        (TauCeti.summable_prime_inv_sq_gt (a : ℝ)).sum_le_tsum _ fun n _ ↦ by
          split_ifs <;> positivity
    _ ≤ 4 / (a : ℝ) := TauCeti.tsum_prime_inv_sq_gt_le ha_pos

/-- Finite prime tail bound `∑_{p ∈ Ioc a b, p.Prime} (1 / (p - 1) - 1 / p) ≤ 8 / a`. -/
lemma sum_primes_Ioc_inv_sub_one_sub_inv_le {a b : ℕ} (ha : 0 < a) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ)) ≤
      8 / (a : ℝ) := by
  calc ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ))
      ≤ ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, 2 * ((1 : ℝ) / (p : ℝ) ^ 2) :=
        Finset.sum_le_sum fun p hp ↦ by
          have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Finset.mem_filter.mp hp).2.two_le
          have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
          have h0 : (p : ℝ) ≠ 0 := by linarith
          have heq : (1 : ℝ) / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            field_simp [h1, h0]; ring
          rw [heq]
          have hden : (p : ℝ) ^ 2 ≤ 2 * ((p : ℝ) * ((p : ℝ) - 1)) := by nlinarith
          have : 1 / ((p : ℝ) * ((p : ℝ) - 1)) = 2 / (2 * ((p : ℝ) * ((p : ℝ) - 1))) := by
            field_simp [h0, h1]
          rw [this, show 2 * ((1 : ℝ) / (p : ℝ) ^ 2) = 2 / (p : ℝ) ^ 2 by ring]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = 2 * ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * (4 / (a : ℝ)) := mul_le_mul_of_nonneg_left (sum_primes_Ioc_inv_sq_le ha) (by norm_num)
    _ = 8 / (a : ℝ) := by ring

/-- Elementary Mertens bound `m / φ(m) ≤ C * log m` for `m ≥ 2`. -/
lemma exists_div_totient_le_log :
    ∃ C > 0, ∀ m : ℕ, 2 ≤ m → (m : ℝ) / (m.totient : ℝ) ≤ C * Real.log (m : ℝ) := by
  obtain ⟨B, hB⟩ := exists_mertens_second
  let C0 : ℝ := B + 2 * (Real.log 4 + 4) / Real.log 2 + 8
  refine ⟨Real.exp C0, Real.exp_pos C0, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
  have htot_eq : (m : ℝ) / (m.totient : ℝ) =
      ∏ p ∈ m.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
    have hprod := Nat.totient_eq_mul_prod_factors m
    have htot_pos : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hprod_r : (m.totient : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - ((p : ℝ))⁻¹) := by
      have hrat := Nat.totient_eq_mul_prod_factors m
      have := congrArg (fun x : ℚ ↦ (x : ℝ)) hrat
      push_cast at this
      exact this
    rw [hprod_r]
    have hne : ∏ p ∈ m.primeFactors, (1 - ((p : ℝ))⁻¹) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primeFactors hp).two_le
        have : ((p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
    rw [div_mul_eq_div_div, div_self hm_pos.ne', one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primeFactors hp).two_le
    have h0 : (p : ℝ) ≠ 0 := by linarith
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [h0, h1]; ring
  rw [htot_eq]
  have hexp_le : ∏ p ∈ m.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ≤
      Real.exp (∑ p ∈ m.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)) := by
    rw [Real.exp_sum]
    have hprod_ind : ∀ (s : Finset ℕ), (∀ p ∈ s, 2 ≤ p) →
        ∏ p ∈ s, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ≤ ∏ p ∈ s, Real.exp ((1 : ℝ) / ((p : ℝ) - 1)) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha2 : (2 : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (hs a (Finset.mem_insert_self a t))
        have hnn : 0 ≤ (1 : ℝ) / ((a : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
        have hstep : 1 + (1 : ℝ) / ((a : ℝ) - 1) ≤ Real.exp ((1 : ℝ) / ((a : ℝ) - 1)) := by
          linarith [Real.add_one_le_exp ((1 : ℝ) / ((a : ℝ) - 1))]
        exact mul_le_mul hstep (ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
          (Finset.prod_nonneg fun p hp ↦ by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (hs p (Finset.mem_insert_of_mem hp))
            linarith [div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ (p : ℝ) - 1)])
          (Real.exp_pos _).le
    exact hprod_ind m.primeFactors fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
  have hsub : m.primeFactors ⊆ Nat.primesLE m := fun p hp ↦
    Nat.mem_primesLE.mpr ⟨Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp),
      Nat.prime_of_mem_primeFactors hp⟩
  have hsum_le : ∑ p ∈ m.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) ≤
      Real.log (Real.log (m : ℝ)) + C0 := by
    have h1 : ∑ p ∈ m.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) ≤
        ∑ p ∈ Nat.primesLE m, (1 : ℝ) / ((p : ℝ) - 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).2.two_le
        exact div_nonneg zero_le_one (by linarith)
    have hsplit : ∑ p ∈ Nat.primesLE m, (1 : ℝ) / ((p : ℝ) - 1) =
        (∑ p ∈ Nat.primesLE m, (1 : ℝ) / (p : ℝ)) +
        ∑ p ∈ Nat.primesLE m, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdiff : ∑ p ∈ Nat.primesLE m, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ)) ≤ 8 := by
      have hsub_Ioc : Nat.primesLE m ⊆ (Finset.Ioc 1 m).filter Nat.Prime := fun p hp ↦ by
        rcases Nat.mem_primesLE.mp hp with ⟨hle, hpr⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpr.one_lt, hle⟩, hpr⟩
      have hnn : ∀ p ∈ (Finset.Ioc 1 m).filter Nat.Prime,
          0 ≤ (1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ) := fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Finset.mem_filter.mp hp).2.two_le
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
      exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc fun p hp _ ↦ hnn p hp).trans
        (sum_primes_Ioc_inv_sub_one_sub_inv_le (a := 1) (b := m) Nat.one_pos)).trans (by norm_num)
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hM := (abs_le.mp (hB (m : ℝ) hm_r)).2
    rw [Nat.floor_natCast] at hM
    have hlog_ge : Real.log 2 ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) hm_r
    have herr : 2 * (Real.log 4 + 4) / Real.log (m : ℝ) ≤
        2 * (Real.log 4 + 4) / Real.log 2 :=
      div_le_div_of_nonneg_left (by positivity) (Real.log_pos one_lt_two) hlog_ge
    linarith [h1, hsplit, hdiff, hM, herr]
  calc ∏ p ∈ m.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1))
      ≤ Real.exp (∑ p ∈ m.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)) := hexp_le
    _ ≤ Real.exp (Real.log (Real.log (m : ℝ)) + C0) := Real.exp_le_exp.mpr hsum_le
    _ = Real.exp C0 * Real.log (m : ℝ) := by
        rw [Real.exp_add, Real.exp_log hlog_pos]; ring

/-- Elementary bound `∏_{p ≤ z} p / (p - 1) ≤ C * log z` for `z ≥ 2`. -/
lemma exists_prod_primesLE_div_sub_one_le :
    ∃ C > 0, ∀ z : ℕ, 2 ≤ z →
      ∏ p ∈ Nat.primesLE z, ((p : ℝ) / ((p : ℝ) - 1)) ≤ C * Real.log (z : ℝ) := by
  obtain ⟨B, hB⟩ := exists_mertens_second
  let C0 : ℝ := B + 2 * (Real.log 4 + 4) / Real.log 2 + 8
  refine ⟨Real.exp C0, Real.exp_pos C0, fun z hz ↦ ?_⟩
  have hlog_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast hz)
  have hrew : ∏ p ∈ Nat.primesLE z, ((p : ℝ) / ((p : ℝ) - 1)) =
      ∏ p ∈ Nat.primesLE z, (1 + (1 : ℝ) / ((p : ℝ) - 1)) :=
    Finset.prod_congr rfl fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primesLE hp).two_le
      have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [h1]; ring
  rw [hrew]
  have hexp_le : ∏ p ∈ Nat.primesLE z, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ≤
      Real.exp (∑ p ∈ Nat.primesLE z, (1 : ℝ) / ((p : ℝ) - 1)) := by
    rw [Real.exp_sum]
    have hprod_ind : ∀ (s : Finset ℕ), (∀ p ∈ s, 2 ≤ p) →
        ∏ p ∈ s, (1 + (1 : ℝ) / ((p : ℝ) - 1)) ≤ ∏ p ∈ s, Real.exp ((1 : ℝ) / ((p : ℝ) - 1)) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha2 : (2 : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (hs a (Finset.mem_insert_self a t))
        have hnn : 0 ≤ (1 : ℝ) / ((a : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
        have hstep : 1 + (1 : ℝ) / ((a : ℝ) - 1) ≤ Real.exp ((1 : ℝ) / ((a : ℝ) - 1)) := by
          linarith [Real.add_one_le_exp ((1 : ℝ) / ((a : ℝ) - 1))]
        exact mul_le_mul hstep (ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
          (Finset.prod_nonneg fun p hp ↦ by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (hs p (Finset.mem_insert_of_mem hp))
            linarith [div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ (p : ℝ) - 1)])
          (Real.exp_pos _).le
    exact hprod_ind (Nat.primesLE z) fun p hp ↦ (Nat.mem_primesLE.mp hp).2.two_le
  have hsplit : ∑ p ∈ Nat.primesLE z, (1 : ℝ) / ((p : ℝ) - 1) =
      (∑ p ∈ Nat.primesLE z, (1 : ℝ) / (p : ℝ)) +
      ∑ p ∈ Nat.primesLE z, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiff : ∑ p ∈ Nat.primesLE z, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ)) ≤ 8 := by
    have hsub_Ioc : Nat.primesLE z ⊆ (Finset.Ioc 1 z).filter Nat.Prime := fun p hp ↦ by
      rcases Nat.mem_primesLE.mp hp with ⟨hle, hpr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpr.one_lt, hle⟩, hpr⟩
    have hnn : ∀ p ∈ (Finset.Ioc 1 z).filter Nat.Prime,
        0 ≤ (1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ) := fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Finset.mem_filter.mp hp).2.two_le
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
    exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc fun p hp _ ↦ hnn p hp).trans
      (sum_primes_Ioc_inv_sub_one_sub_inv_le (a := 1) (b := z) Nat.one_pos)).trans (by norm_num)
  have hz_r : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hM := (abs_le.mp (hB (z : ℝ) hz_r)).2
  rw [Nat.floor_natCast] at hM
  have herr : 2 * (Real.log 4 + 4) / Real.log (z : ℝ) ≤ 2 * (Real.log 4 + 4) / Real.log 2 :=
    div_le_div_of_nonneg_left (by positivity) (Real.log_pos one_lt_two)
      (Real.log_le_log (by norm_num) hz_r)
  calc ∏ p ∈ Nat.primesLE z, (1 + (1 : ℝ) / ((p : ℝ) - 1))
      ≤ Real.exp (∑ p ∈ Nat.primesLE z, (1 : ℝ) / ((p : ℝ) - 1)) := hexp_le
    _ ≤ Real.exp (Real.log (Real.log (z : ℝ)) + C0) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp C0 * Real.log (z : ℝ) := by
        rw [Real.exp_add, Real.exp_log hlog_pos]; ring

/-- Telescoping sum on `Ioc a b`. -/
private lemma sum_Ioc_sub_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc a b, (f n - f (n - 1)) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ioc_succ_top hk, ih, Nat.add_sub_cancel]; ring

/-- Discrete summation by parts on `Ioc a b`. -/
private lemma sum_Ioc_mul_sub_eq (c h : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc a b, (c n - c (n - 1)) * h n =
      c b * h b - c a * h a +
      ∑ n ∈ Finset.Ioc a b, c (n - 1) * (h (n - 1) - h n) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ioc_succ_top hk, Finset.sum_Ioc_succ_top hk, ih]
    simp only [Nat.add_sub_cancel]
    ring

/-- Proper prime-power contribution to `∑_{n ∈ Ioc a b} Λ(n) / (n log n)` is at most `10 / √a`. -/
private lemma sum_Ioc_vonMangoldt_proper_powers_le {a b : ℕ} (ha : 3 ≤ a) :
    ∑ n ∈ Finset.Ioc a b,
      (if ¬ n.Prime then vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) else 0) ≤
      10 / Real.sqrt (a : ℝ) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr ha_pos
  -- Each nonzero non-prime term has `n = p ^ k` with `p.Prime` and `k ≥ 2`, and value `1 / (k * p^k) ≤ 1 / p^k`.
  let S_hi : Finset ℕ := (Finset.Ioc ⌊Real.sqrt (a : ℝ)⌋₊ b).filter Nat.Prime
  let S_lo : Finset ℕ := Nat.primesLE ⌊Real.sqrt (a : ℝ)⌋₊
  let K : ℕ := b + 1
  -- Embed every nonzero non-prime `n ∈ Ioc a b` as `(p, k)` with `p ∈ S_hi ∪ S_lo`, `2 ≤ k ≤ K`.
  have hterm_le : ∑ n ∈ Finset.Ioc a b,
      (if ¬ n.Prime then vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) else 0) ≤
      (∑ p ∈ S_hi, ∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / ((p : ℝ) ^ k)) +
      (∑ p ∈ S_lo, ∑ k ∈ Finset.Icc 2 K, (if a < p ^ k then (1 : ℝ) / ((p : ℝ) ^ k) else 0)) := by
    let T := ((Finset.Ioc a b).filter (fun n ↦ ¬ n.Prime ∧ IsPrimePow n))
    have hreduce : ∑ n ∈ Finset.Ioc a b,
        (if ¬ n.Prime then vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) else 0) =
        ∑ n ∈ T, (1 : ℝ) / (n : ℝ) * (vonMangoldt n / Real.log (n : ℝ)) := by
      have : ∀ n ∈ Finset.Ioc a b,
          (if ¬ n.Prime then vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) else 0) =
          (if ¬ n.Prime ∧ IsPrimePow n then (1 : ℝ) / (n : ℝ) * (vonMangoldt n / Real.log (n : ℝ)) else 0) := by
        intro n _
        by_cases hnp : n.Prime
        · simp [hnp]
        · by_cases hpp : IsPrimePow n
          · simp [hnp, hpp]; ring
          · simp [hnp, hpp, vonMangoldt_eq_zero_iff.mpr hpp]
      rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
    rw [hreduce]
    have hle1 : ∑ n ∈ T, (1 : ℝ) / (n : ℝ) * (vonMangoldt n / Real.log (n : ℝ)) ≤
        ∑ n ∈ T, (1 : ℝ) / (n : ℝ) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rcases Finset.mem_filter.mp hn with ⟨hI, _, hpp⟩
      have hna : a < n := (Finset.mem_Ioc.mp hI).1
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hvm : vonMangoldt n ≤ Real.log (n : ℝ) := vonMangoldt_le_log
      have hrat : vonMangoldt n / Real.log (n : ℝ) ≤ 1 := (div_le_one hlog_pos).mpr hvm
      have hinv_nn : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
      nlinarith
    have hmap : T ⊆ (S_hi.biUnion fun p ↦ (Finset.Icc 2 K).image (fun k ↦ p ^ k)) ∪
        (S_lo.biUnion fun p ↦ ((Finset.Icc 2 K).filter (fun k ↦ a < p ^ k)).image (fun k ↦ p ^ k)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hI, hnp, hpp⟩
      rcases Finset.mem_Ioc.mp hI with ⟨hna, hnb⟩
      obtain ⟨p, k, hp_pr, hk_pos, rfl⟩ := hpp
      have hp_nat : p.Prime := Nat.prime_iff.mpr hp_pr
      have hk2 : 2 ≤ k := by
        by_contra hlt; have hk1 : k = 1 := by omega
        subst hk1; exact hnp (by simpa using hp_nat)
      have hp_le_b : p ≤ b := (Nat.le_self_pow (by omega : k ≠ 0) p).trans hnb
      have hk_le_K : k ≤ K := by
        have hlt : k < 2 ^ k := Nat.lt_two_pow_self
        have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp_nat.two_le k
        omega
      by_cases hbig : ⌊Real.sqrt (a : ℝ)⌋₊ < p
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hbig, hp_le_b⟩, hp_nat⟩,
            Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, hk_le_K⟩, rfl⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨p, Nat.mem_primesLE.mpr ⟨le_of_not_gt hbig, hp_nat⟩,
            Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk2, hk_le_K⟩, hna⟩, rfl⟩⟩)
    have hsum_biU : ∀ (s : Finset ℕ) (f : ℕ → Finset ℕ) (g : ℕ → ℝ),
        (∀ x, 0 ≤ g x) → ∑ n ∈ s.biUnion f, g n ≤ ∑ i ∈ s, ∑ n ∈ f i, g n := by
      classical
      intro s f g hg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i t hi ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hi]
        have hu := Finset.sum_union_inter (s₁ := f i) (s₂ := t.biUnion f) (f := g)
        have hnn : 0 ≤ ∑ x ∈ f i ∩ t.biUnion f, g x := Finset.sum_nonneg fun x _ ↦ hg x
        linarith
    calc ∑ n ∈ T, (1 : ℝ) / (n : ℝ) * (vonMangoldt n / Real.log (n : ℝ))
        ≤ ∑ n ∈ T, (1 : ℝ) / (n : ℝ) := hle1
      _ ≤ ∑ n ∈ (S_hi.biUnion fun p ↦ (Finset.Icc 2 K).image (fun k ↦ p ^ k)) ∪
              (S_lo.biUnion fun p ↦ ((Finset.Icc 2 K).filter (fun k ↦ a < p ^ k)).image (fun k ↦ p ^ k)),
            (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ ↦ by positivity
      _ ≤ (∑ n ∈ S_hi.biUnion fun p ↦ (Finset.Icc 2 K).image (fun k ↦ p ^ k), (1 : ℝ) / (n : ℝ)) +
          (∑ n ∈ S_lo.biUnion fun p ↦ ((Finset.Icc 2 K).filter (fun k ↦ a < p ^ k)).image (fun k ↦ p ^ k),
            (1 : ℝ) / (n : ℝ)) := by
          have hu := Finset.sum_union_inter
            (s₁ := S_hi.biUnion fun p ↦ (Finset.Icc 2 K).image (fun k ↦ p ^ k))
            (s₂ := S_lo.biUnion fun p ↦ ((Finset.Icc 2 K).filter (fun k ↦ a < p ^ k)).image (fun k ↦ p ^ k))
            (f := fun n ↦ (1 : ℝ) / (n : ℝ))
          have hnn : 0 ≤ ∑ x ∈ (S_hi.biUnion fun p ↦ (Finset.Icc 2 K).image (fun k ↦ p ^ k)) ∩
              (S_lo.biUnion fun p ↦ ((Finset.Icc 2 K).filter (fun k ↦ a < p ^ k)).image (fun k ↦ p ^ k)),
              (1 : ℝ) / (x : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
          linarith
      _ ≤ (∑ p ∈ S_hi, ∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / ((p : ℝ) ^ k)) +
          (∑ p ∈ S_lo, ∑ k ∈ Finset.Icc 2 K, (if a < p ^ k then (1 : ℝ) / ((p : ℝ) ^ k) else 0)) := by
          refine add_le_add ?_ ?_
          · refine (hsum_biU S_hi _ _ fun _ ↦ by positivity).trans (Finset.sum_le_sum fun p _ ↦ ?_)
            exact (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity).trans_eq
              (Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl)
          · refine (hsum_biU S_lo _ _ fun _ ↦ by positivity).trans (Finset.sum_le_sum fun p _ ↦ ?_)
            exact (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity).trans_eq
              (by rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> push_cast <;> rfl)
  -- Geometric series helper: `∑_{k=m}^{K} (1/p)^k ≤ 2 / p^m` for `p ≥ 2`.
  have hgeom : ∀ {p : ℕ}, 2 ≤ p → ∀ (m : ℕ),
      ∑ k ∈ Finset.Icc m K, (1 : ℝ) / ((p : ℝ) ^ k) ≤ 2 / (p : ℝ) ^ m := by
    intro p hp m
    by_cases hmK : K < m
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    · have hp_r : (2 : ℝ) ≤ p := by exact_mod_cast hp
      have hp_pos : (0 : ℝ) < p := by linarith
      have hr_nn : 0 ≤ (1 : ℝ) / p := by positivity
      have hr_lt : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp_r
      have hbij : ∑ k ∈ Finset.Icc m K, (1 : ℝ) / ((p : ℝ) ^ k) =
          (1 / (p : ℝ) ^ m) * ∑ j ∈ Finset.range (K - m + 1), ((1 : ℝ) / (p : ℝ)) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k - m) ?_ ?_ ?_ ?_
        · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
        · intro k₁ h₁ k₂ h₂ heq
          have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega
        · intro j hj; exact ⟨m + j, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega), by omega⟩
        · intro k hk
          have hkm : m ≤ k := (Finset.mem_Icc.mp hk).1
          rw [one_div_pow, show (1 : ℝ) / (p : ℝ) ^ m * (1 / (p : ℝ) ^ (k - m)) =
            1 / ((p : ℝ) ^ m * (p : ℝ) ^ (k - m)) by ring, ← pow_add,
            show m + (k - m) = k by omega]
      rw [hbij]
      have hsum_le : ∑ j ∈ Finset.range (K - m + 1), ((1 : ℝ) / (p : ℝ)) ^ j ≤ 2 := by
        calc ∑ j ∈ Finset.range (K - m + 1), ((1 : ℝ) / (p : ℝ)) ^ j
            ≤ ∑ j ∈ Finset.range (K - m + 1), ((1 : ℝ) / 2) ^ j :=
              Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hr_nn hr_lt j
          _ = (1 - ((1 : ℝ) / 2) ^ (K - m + 1)) / (1 - 1 / 2) := by
              rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]; ring
          _ ≤ 1 / (1 / 2) := by
              have hnn : 0 ≤ ((1 : ℝ) / 2) ^ (K - m + 1) := by positivity
              rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
              exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
          _ = 2 := by norm_num
      calc (1 / (p : ℝ) ^ m) * ∑ j ∈ Finset.range (K - m + 1), ((1 : ℝ) / (p : ℝ)) ^ j
          ≤ (1 / (p : ℝ) ^ m) * 2 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 2 / (p : ℝ) ^ m := by ring
  -- Bound Part 1 (`p > √a`): `≤ 8 / √a`
  have hpart1 : ∑ p ∈ S_hi, ∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / ((p : ℝ) ^ k) ≤
      8 / Real.sqrt (a : ℝ) := by
    calc ∑ p ∈ S_hi, ∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / ((p : ℝ) ^ k)
        ≤ ∑ p ∈ S_hi, 2 / (p : ℝ) ^ 2 :=
          Finset.sum_le_sum fun p hp ↦ hgeom (Finset.mem_filter.mp hp).2.two_le 2
      _ = 2 * ∑ p ∈ S_hi, (if p.Prime ∧ Real.sqrt (a : ℝ) < (p : ℝ) then ((p : ℝ) ^ 2)⁻¹ else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
          rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
          have hgt : Real.sqrt (a : ℝ) < (p : ℝ) :=
            Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hI).1
          simp [hpr, hgt]; ring
      _ ≤ 2 * ∑' n : ℕ, (if n.Prime ∧ Real.sqrt (a : ℝ) < (n : ℝ) then ((n : ℝ) ^ 2)⁻¹ else 0) :=
          mul_le_mul_of_nonneg_left
            ((TauCeti.summable_prime_inv_sq_gt (Real.sqrt (a : ℝ))).sum_le_tsum _ fun n _ ↦ by
              split_ifs <;> positivity) (by norm_num)
      _ ≤ 2 * (4 / Real.sqrt (a : ℝ)) :=
          mul_le_mul_of_nonneg_left (TauCeti.tsum_prime_inv_sq_gt_le hsq_pos) (by norm_num)
      _ = 8 / Real.sqrt (a : ℝ) := by ring
  -- Bound Part 2 (`p ≤ √a`): `≤ 2 / √a`
  have hpart2 : ∑ p ∈ S_lo, ∑ k ∈ Finset.Icc 2 K,
      (if a < p ^ k then (1 : ℝ) / ((p : ℝ) ^ k) else 0) ≤ 2 / Real.sqrt (a : ℝ) := by
    have hfl_le : (⌊Real.sqrt (a : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (a : ℝ) := Nat.floor_le hsq_pos.le
    calc ∑ p ∈ S_lo, ∑ k ∈ Finset.Icc 2 K,
            (if a < p ^ k then (1 : ℝ) / ((p : ℝ) ^ k) else 0)
        ≤ ∑ p ∈ S_lo, 2 / (a : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_pr := Nat.prime_of_mem_primesLE hp
          by_cases hex : ((Finset.Icc 2 K).filter (fun k ↦ a < p ^ k)).Nonempty
          · let m := ((Finset.Icc 2 K).filter (fun k ↦ a < p ^ k)).min' hex
            have hm_mem := Finset.mem_filter.mp (Finset.min'_mem _ hex)
            have hm_gt : (a : ℝ) < (p : ℝ) ^ m := by exact_mod_cast hm_mem.2
            have hsub_m : (Finset.Icc 2 K).filter (fun k ↦ a < p ^ k) ⊆ Finset.Icc m K :=
              fun k hk ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le _ k hk,
                (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2⟩
            calc ∑ k ∈ Finset.Icc 2 K, (if a < p ^ k then (1 : ℝ) / ((p : ℝ) ^ k) else 0)
                = ∑ k ∈ (Finset.Icc 2 K).filter (fun k ↦ a < p ^ k), (1 : ℝ) / ((p : ℝ) ^ k) := by
                    rw [Finset.sum_filter]
              _ ≤ ∑ k ∈ Finset.Icc m K, (1 : ℝ) / ((p : ℝ) ^ k) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub_m fun _ _ _ ↦ by positivity
              _ ≤ 2 / (p : ℝ) ^ m := hgeom hp_pr.two_le m
              _ ≤ 2 / (a : ℝ) := div_le_div_of_nonneg_left (by norm_num) ha_pos hm_gt.le
          · rw [Finset.not_nonempty_iff_eq_empty] at hex
            have hzero : ∑ k ∈ Finset.Icc 2 K,
                (if a < p ^ k then (1 : ℝ) / ((p : ℝ) ^ k) else 0) = 0 := by
              rw [← Finset.sum_filter, hex, Finset.sum_empty]
            rw [hzero]; positivity
      _ = (S_lo.card : ℝ) * (2 / (a : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (⌊Real.sqrt (a : ℝ)⌋₊ : ℝ) * (2 / (a : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : S_lo.card ≤ ⌊Real.sqrt (a : ℝ)⌋₊ :=
            (Finset.card_le_card (show S_lo ⊆ Finset.Icc 1 ⌊Real.sqrt (a : ℝ)⌋₊ from fun p hp ↦
              Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos,
                (Nat.mem_primesLE.mp hp).1⟩)).trans_eq (by rw [Nat.card_Icc]; omega)
          exact_mod_cast hcard
      _ ≤ Real.sqrt (a : ℝ) * (2 / (a : ℝ)) :=
          mul_le_mul_of_nonneg_right hfl_le (by positivity)
      _ = 2 / Real.sqrt (a : ℝ) := by
          have : Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) = (a : ℝ) := Real.mul_self_sqrt ha_pos.le
          field_simp [hsq_pos.ne']
          linarith
  have hsum_eq : 8 / Real.sqrt (a : ℝ) + 2 / Real.sqrt (a : ℝ) = 10 / Real.sqrt (a : ℝ) := by ring
  linarith [hterm_le, hpart1, hpart2, hsum_eq]

/-- Uniform Siegel–Walfisz reciprocal prime sum in arithmetic progressions:
for every `A > 0`, there exists `C > 0` such that for all `3 ≤ a ≤ b`, `1 ≤ m ≤ (log a)^(A+2)`,
and `r.Coprime m`,
`|∑_{p ∈ Ioc a b, p prime, p % m = r % m} 1/p - (log log b - log log a) / φ(m)|
  ≤ C / (log a)^A + 12 / √a`. -/
theorem exists_sum_primes_Ioc_mod_inv_approx (A : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ (a b m r : ℕ), 3 ≤ a → a ≤ b → 1 ≤ m →
      (m : ℝ) ≤ (Real.log (a : ℝ)) ^ (A + 2) → Nat.Coprime r m →
      |(∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m), (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) / (m.totient : ℝ)| ≤
        C / (Real.log (a : ℝ)) ^ A + 12 / Real.sqrt (a : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_prime_ap (A + 2) (by linarith)
  refine ⟨6 * C₁, by linarith, fun a b m r ha hab hm hm_le hcop ↦ ?_⟩
  let h : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) * Real.log (n : ℝ))
  have hlog_ge_one : ∀ n : ℕ, 3 ≤ n → 1 < Real.log (n : ℝ) := fun n hn ↦ by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
  have hh_pos : ∀ n : ℕ, 3 ≤ n → 0 < h n := fun n hn ↦ by
    dsimp [h]
    exact div_pos one_pos (mul_pos (Nat.cast_pos.mpr (by omega))
      (lt_trans zero_lt_one (hlog_ge_one n hn)))
  have hh_diff : ∀ n : ℕ, 4 ≤ n →
      0 ≤ h (n - 1) - h n ∧ h (n - 1) - h n ≤ 4 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
    intro n hn
    have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hm_r : (3 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n - 1)
    have hlog_n : 1 < Real.log (n : ℝ) := hlog_ge_one n (by omega)
    have hlog_m : 1 < Real.log ((n - 1 : ℕ) : ℝ) := hlog_ge_one (n - 1) (by omega)
    have hlog_le : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast (by omega : n - 1 ≤ n))
    have hm_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hden_m : 0 < ((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ) : ℝ) := by positivity
    have hden_n : 0 < (n : ℝ) * Real.log (n : ℝ) := by positivity
    constructor
    · dsimp [h]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hden_m
        (mul_le_mul (by linarith [hm_eq]) hlog_le (by linarith) (by linarith)))
    · have hlog_diff : Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) ≤ 1 / ((n - 1 : ℕ) : ℝ) := by
        have hx : 0 < (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by positivity
        have h1 := Real.log_le_sub_one_of_pos hx
        rw [Real.log_div (by linarith) (by linarith)] at h1
        have heq : (n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 = 1 / ((n - 1 : ℕ) : ℝ) := by
          rw [hm_eq]; field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]; ring
        linarith
      have hnum : (n : ℝ) * Real.log (n : ℝ) - ((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ) : ℝ) ≤
          2 * Real.log (n : ℝ) := by
        have h1 : (n : ℝ) * Real.log (n : ℝ) - ((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ) : ℝ) =
            Real.log (n : ℝ) + ((n - 1 : ℕ) : ℝ) * (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) := by
          rw [hm_eq]; ring
        have h2 : ((n - 1 : ℕ) : ℝ) * (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hlog_diff (by positivity : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ))
          rwa [mul_one_div_cancel (by linarith : ((n - 1 : ℕ) : ℝ) ≠ 0)] at this
        linarith
      dsimp [h]
      rw [div_sub_div _ _ hden_m.ne' hden_n.ne', one_mul, mul_one]
      calc ((n : ℝ) * Real.log (n : ℝ) - ((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ) : ℝ)) /
              (((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ) : ℝ) * ((n : ℝ) * Real.log (n : ℝ)))
          ≤ (2 * Real.log (n : ℝ)) /
              (((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ) : ℝ) * ((n : ℝ) * Real.log (n : ℝ))) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = 2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) *
              (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (Real.log (n : ℝ) / Real.log ((n - 1 : ℕ) : ℝ))) := by
            have hln : Real.log (n : ℝ) ≠ 0 := by linarith
            field_simp [hden_m.ne', hden_n.ne', hln]
        _ ≤ 2 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hn_div : (n : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 4 / 3 := by
              rw [hm_eq, div_le_iff₀ (by linarith)]; linarith
            have hl_div : Real.log (n : ℝ) / Real.log ((n - 1 : ℕ) : ℝ) ≤ 3 / 2 := by
              have h1 : 1 / ((n - 1 : ℕ) : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hm_r
              rw [div_le_iff₀ (by linarith)]; linarith [hlog_diff, h1, hlog_m]
            have hnn1 : 0 ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by positivity
            have hnn2 : 0 ≤ Real.log (n : ℝ) / Real.log ((n - 1 : ℕ) : ℝ) := by positivity
            nlinarith
        _ = 4 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by ring
  -- Define error `E n = ∑_{1 ≤ k ≤ n, k % m = r % m} Λ(k) - n / φ(m)`
  let E : ℕ → ℝ := fun n ↦
    (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k % m = r % m), vonMangoldt k) -
      (n : ℝ) / (m.totient : ℝ)
  have hE_bound : ∀ n : ℕ, a ≤ n → |E n| ≤ C₁ * (n : ℝ) / (Real.log (n : ℝ)) ^ (A + 2) := by
    intro n hn
    have hlog_le : Real.log (a : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hn)
    have hlog_a_pos : 0 < Real.log (a : ℝ) := lt_trans zero_lt_one (hlog_ge_one a ha)
    have hm_n : (m : ℝ) ≤ (Real.log (n : ℝ)) ^ (A + 2) :=
      hm_le.trans (Real.rpow_le_rpow hlog_a_pos.le hlog_le (by linarith))
    exact hSW n m r (by omega) hm hm_n hcop
  have hE_diff : ∀ n : ℕ, 1 ≤ n →
      E n - E (n - 1) = (if n % m = r % m then vonMangoldt n else 0) - (1 : ℝ) / (m.totient : ℝ) := by
    intro n hn
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
    dsimp [E]
    rw [hsplit, Finset.filter_insert]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    split_ifs with hmod
    · rw [Finset.sum_insert (fun h ↦ hnot (Finset.mem_filter.mp h).1), hcast]; ring
    · rw [hcast]; ring
  -- Telescoping bound `∑_{n ∈ Ioc a b} 1 / (n * log(n-1) * log n) ≤ 1 / log a`
  have htel_inv_log : ∑ n ∈ Finset.Ioc a b,
      (1 : ℝ) / ((n : ℝ) * Real.log ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ)) ≤
      1 / Real.log (a : ℝ) - 1 / Real.log (b : ℝ) := by
    have hstep : ∀ n ∈ Finset.Ioc a b,
        (1 : ℝ) / ((n : ℝ) * Real.log ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ)) ≤
        1 / Real.log ((n - 1 : ℕ) : ℝ) - 1 / Real.log (n : ℝ) := by
      intro n hn
      have ha_lt : a < n := (Finset.mem_Ioc.mp hn).1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog_m : 0 < Real.log ((n - 1 : ℕ) : ℝ) := lt_trans zero_lt_one (hlog_ge_one (n - 1) (by omega))
      have hlog_n : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one (hlog_ge_one n (by omega))
      have hlog_gap : (1 : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
        have hx : 0 < ((n - 1 : ℕ) : ℝ) / (n : ℝ) :=
          div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
        have h1 := Real.log_le_sub_one_of_pos hx
        rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) hn_pos.ne'] at h1
        have heq : ((n - 1 : ℕ) : ℝ) / (n : ℝ) - 1 = -(1 / (n : ℝ)) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hn_pos.ne']; ring
        linarith
      rw [div_sub_div _ _ hlog_m.ne' hlog_n.ne', one_mul, mul_one]
      calc (1 : ℝ) / ((n : ℝ) * Real.log ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ))
          = ((1 : ℝ) / (n : ℝ)) / (Real.log ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by ring
        _ ≤ (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) /
              (Real.log ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ)) :=
            div_le_div_of_nonneg_right hlog_gap (mul_pos hlog_m hlog_n).le
    have htelescope : ∑ n ∈ Finset.Ioc a b,
        (1 / Real.log ((n - 1 : ℕ) : ℝ) - 1 / Real.log (n : ℝ)) =
        1 / Real.log (a : ℝ) - 1 / Real.log (b : ℝ) := by
      clear hstep
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ioc_succ_top hk, ih, Nat.add_sub_cancel]; ring
    exact (Finset.sum_le_sum hstep).trans_eq htelescope
  -- Abel summation bound: `|∑_{Ioc a b} (E n - E(n-1)) * h n| ≤ 6 * C₁ / (log a)^A`
  have hlog_a_gt1 : 1 < Real.log (a : ℝ) := hlog_ge_one a ha
  have hlog_a_pos : 0 < Real.log (a : ℝ) := lt_trans zero_lt_one hlog_a_gt1
  have habel : |∑ n ∈ Finset.Ioc a b, (E n - E (n - 1)) * h n| ≤ 6 * C₁ / (Real.log (a : ℝ)) ^ A := by
    rw [sum_Ioc_mul_sub_eq E h hab]
    have hbd_end : ∀ n : ℕ, a ≤ n → |E n * h n| ≤ C₁ / (Real.log (a : ℝ)) ^ A := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hln_gt1 : 1 < Real.log (n : ℝ) := hlog_ge_one n (by omega)
      have hln_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one hln_gt1
      have hla_le : Real.log (a : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hn)
      rw [abs_mul, abs_of_pos (hh_pos n (by omega))]
      calc |E n| * h n
          ≤ (C₁ * (n : ℝ) / (Real.log (n : ℝ)) ^ (A + 2)) * (1 / ((n : ℝ) * Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (hE_bound n hn) (hh_pos n (by omega)).le
        _ = C₁ / (Real.log (n : ℝ)) ^ (A + 3) := by
            have : (Real.log (n : ℝ)) ^ (A + 2) * Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ (A + 3) := by
              conv_lhs => arg 2; rw [← Real.rpow_one (Real.log (n : ℝ))]
              rw [← Real.rpow_add hln_pos]; ring_nf
            rw [← this]; field_simp [hn_pos.ne', hln_pos.ne']
        _ ≤ C₁ / (Real.log (a : ℝ)) ^ A := by
            refine div_le_div_of_nonneg_left hC₁_pos.le (Real.rpow_pos_of_pos hlog_a_pos A) ?_
            exact (Real.rpow_le_rpow hlog_a_pos.le hla_le hA.le).trans
              (Real.rpow_le_rpow_of_exponent_le hln_gt1.le (by linarith))
    have hbd_mid : |∑ n ∈ Finset.Ioc a b, E (n - 1) * (h (n - 1) - h n)| ≤
        4 * C₁ / (Real.log (a : ℝ)) ^ A := by
      calc |∑ n ∈ Finset.Ioc a b, E (n - 1) * (h (n - 1) - h n)|
          ≤ ∑ n ∈ Finset.Ioc a b, |E (n - 1) * (h (n - 1) - h n)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ioc a b,
              (4 * C₁ / (Real.log (a : ℝ)) ^ A) *
                ((1 : ℝ) / ((n : ℝ) * Real.log ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ))) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have ha_lt : a < n := (Finset.mem_Ioc.mp hn).1
            have hn4 : 4 ≤ n := by omega
            have hd := hh_diff n hn4
            have hE := hE_bound (n - 1) (by omega)
            have hln_m_gt1 : 1 < Real.log ((n - 1 : ℕ) : ℝ) := hlog_ge_one (n - 1) (by omega)
            have hln_m_pos : 0 < Real.log ((n - 1 : ℕ) : ℝ) := lt_trans zero_lt_one hln_m_gt1
            have hln_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one (hlog_ge_one n (by omega))
            have hla_le : Real.log (a : ℝ) ≤ Real.log ((n - 1 : ℕ) : ℝ) :=
              Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : a ≤ n - 1))
            have hnm_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            rw [abs_mul, abs_of_nonneg hd.1]
            calc |E (n - 1)| * (h (n - 1) - h n)
                ≤ (C₁ * ((n - 1 : ℕ) : ℝ) / (Real.log ((n - 1 : ℕ) : ℝ)) ^ (A + 2)) *
                    (4 / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) :=
                  mul_le_mul hE hd.2 hd.1 (by positivity)
              _ ≤ (C₁ * (n : ℝ) / (Real.log ((n - 1 : ℕ) : ℝ)) ^ (A + 2)) *
                    (4 / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnm_le hC₁_pos.le)
                      (by positivity)) (by positivity)
              _ = (4 * C₁ / (Real.log ((n - 1 : ℕ) : ℝ)) ^ (A + 1)) *
                    ((1 : ℝ) / ((n : ℝ) * Real.log ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ))) := by
                  have hpow : (Real.log ((n - 1 : ℕ) : ℝ)) ^ (A + 2) =
                      (Real.log ((n - 1 : ℕ) : ℝ)) ^ (A + 1) * Real.log ((n - 1 : ℕ) : ℝ) := by
                    rw [show A + 2 = (A + 1) + 1 by ring, Real.rpow_add hln_m_pos, Real.rpow_one]
                  rw [hpow]; field_simp [hn_pos.ne', hln_m_pos.ne', hln_pos.ne']
              _ ≤ (4 * C₁ / (Real.log (a : ℝ)) ^ A) *
                    ((1 : ℝ) / ((n : ℝ) * Real.log ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ))) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  refine div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hlog_a_pos A) ?_
                  exact (Real.rpow_le_rpow hlog_a_pos.le hla_le hA.le).trans
                    (Real.rpow_le_rpow_of_exponent_le hln_m_gt1.le (by linarith))
        _ = (4 * C₁ / (Real.log (a : ℝ)) ^ A) *
              ∑ n ∈ Finset.Ioc a b,
                (1 : ℝ) / ((n : ℝ) * Real.log ((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ (4 * C₁ / (Real.log (a : ℝ)) ^ A) * (1 / Real.log (a : ℝ) - 1 / Real.log (b : ℝ)) :=
            mul_le_mul_of_nonneg_left htel_inv_log (by positivity)
        _ ≤ (4 * C₁ / (Real.log (a : ℝ)) ^ A) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 : 1 / Real.log (a : ℝ) ≤ 1 := (div_le_one hlog_a_pos).mpr hlog_a_gt1.le
            have h2 : 0 ≤ 1 / Real.log (b : ℝ) :=
              div_nonneg zero_le_one (lt_trans zero_lt_one (hlog_ge_one b (by omega))).le
            linarith
        _ = 4 * C₁ / (Real.log (a : ℝ)) ^ A := mul_one _
    calc |E b * h b - E a * h a + ∑ n ∈ Finset.Ioc a b, E (n - 1) * (h (n - 1) - h n)|
        ≤ |E b * h b - E a * h a| + |∑ n ∈ Finset.Ioc a b, E (n - 1) * (h (n - 1) - h n)| :=
          abs_add_le _ _
      _ ≤ (|E b * h b| + |E a * h a|) + |∑ n ∈ Finset.Ioc a b, E (n - 1) * (h (n - 1) - h n)| :=
          add_le_add_left (abs_sub _ _) _
      _ ≤ (C₁ / (Real.log (a : ℝ)) ^ A + C₁ / (Real.log (a : ℝ)) ^ A) +
            4 * C₁ / (Real.log (a : ℝ)) ^ A :=
          add_le_add (add_le_add (hbd_end b hab) (hbd_end a le_rfl)) hbd_mid
      _ = 6 * C₁ / (Real.log (a : ℝ)) ^ A := by ring
  -- Rewrite the Abel sum into `AP_vonMangoldt - (1 / φ(m)) * ∑ h n`
  have hsum_eq : ∑ n ∈ Finset.Ioc a b, (E n - E (n - 1)) * h n =
      (∑ n ∈ Finset.Ioc a b, (if n % m = r % m then vonMangoldt n * h n else 0)) -
      (∑ n ∈ Finset.Ioc a b, h n) / (m.totient : ℝ) := by
    calc ∑ n ∈ Finset.Ioc a b, (E n - E (n - 1)) * h n
        = ∑ n ∈ Finset.Ioc a b,
            ((if n % m = r % m then vonMangoldt n * h n else 0) - h n / (m.totient : ℝ)) :=
          Finset.sum_congr rfl fun n hn ↦ by
            have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
            rw [hE_diff n hn1]; split_ifs <;> ring
      _ = (∑ n ∈ Finset.Ioc a b, (if n % m = r % m then vonMangoldt n * h n else 0)) -
            (∑ n ∈ Finset.Ioc a b, h n) / (m.totient : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  -- Compare `∑ h n` to `log log b - log log a` (error ≤ 1 / a ≤ 1 / √a)
  have hloglog_err : |(∑ n ∈ Finset.Ioc a b, h n) -
      (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)))| ≤ 1 / Real.sqrt (a : ℝ) := by
    have hstep_lo : ∀ n ∈ Finset.Ioc a b,
        h n ≤ Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ)) := by
      intro n hn
      have ha_lt : a < n := (Finset.mem_Ioc.mp hn).1
      have hln : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one (hlog_ge_one n (by omega))
      have hlm : 0 < Real.log ((n - 1 : ℕ) : ℝ) := lt_trans zero_lt_one (hlog_ge_one (n - 1) (by omega))
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hlm hln)
      rw [Real.log_div hlm.ne' hln.ne'] at h1
      have h2 := Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr (by omega : 0 < n - 1)) hn_pos)
      rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) hn_pos.ne'] at h2
      have hsub_n : ((n - 1 : ℕ) : ℝ) / (n : ℝ) - 1 = -(1 / (n : ℝ)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hn_pos.ne']; ring
      have hgap : 1 / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by linarith
      have h3 : (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) / Real.log (n : ℝ) ≤
          Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ)) := by
        have heq : 1 - Real.log ((n - 1 : ℕ) : ℝ) / Real.log (n : ℝ) =
            (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) / Real.log (n : ℝ) := by
          field_simp [hln.ne']
        linarith
      dsimp [h]
      calc 1 / ((n : ℝ) * Real.log (n : ℝ))
          = (1 / (n : ℝ)) / Real.log (n : ℝ) := by ring
        _ ≤ (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right hgap hln.le
        _ ≤ Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ)) := h3
    have hstep_hi : ∀ n ∈ Finset.Ioc a b,
        Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ)) ≤ h (n - 1) := by
      intro n hn
      have ha_lt : a < n := (Finset.mem_Ioc.mp hn).1
      have hln : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one (hlog_ge_one n (by omega))
      have hlm : 0 < Real.log ((n - 1 : ℕ) : ℝ) := lt_trans zero_lt_one (hlog_ge_one (n - 1) (by omega))
      have hm_pos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hln hlm)
      rw [Real.log_div hln.ne' hlm.ne'] at h1
      have h2 := Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr (by omega : 0 < n)) hm_pos)
      rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) hm_pos.ne'] at h2
      have hsub_n : (n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 = 1 / ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hne : (n : ℝ) - 1 ≠ 0 := by
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
          linarith
        field_simp [hne]; ring
      have hgap : Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) ≤ 1 / ((n - 1 : ℕ) : ℝ) := by linarith
      have heq : Real.log (n : ℝ) / Real.log ((n - 1 : ℕ) : ℝ) - 1 =
          (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) / Real.log ((n - 1 : ℕ) : ℝ) := by
        field_simp [hlm.ne']
      dsimp [h]
      calc Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ))
          ≤ (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) / Real.log ((n - 1 : ℕ) : ℝ) := by linarith
        _ ≤ (1 / ((n - 1 : ℕ) : ℝ)) / Real.log ((n - 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hgap hlm.le
        _ = 1 / (((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ) : ℝ)) := by ring
    have htel_ll : ∑ n ∈ Finset.Ioc a b,
        (Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ))) =
        Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) :=
      sum_Ioc_sub_telescope (fun n ↦ Real.log (Real.log (n : ℝ))) hab
    have htel_h : ∑ n ∈ Finset.Ioc a b, (h (n - 1) - h n) = h a - h b := by
      have heq : ∑ n ∈ Finset.Ioc a b, (h (n - 1) - h n) =
          ∑ n ∈ Finset.Ioc a b, ((-h n) - (-h (n - 1))) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq, sum_Ioc_sub_telescope (fun n ↦ -h n) hab]; ring
    have hlo : ∑ n ∈ Finset.Ioc a b, h n ≤
        Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) :=
      (Finset.sum_le_sum hstep_lo).trans_eq htel_ll
    have hhi : (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) -
        ∑ n ∈ Finset.Ioc a b, h n ≤ h a - h b := by
      calc (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) -
              ∑ n ∈ Finset.Ioc a b, h n
          = ∑ n ∈ Finset.Ioc a b,
              ((Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ))) - h n) := by
            rw [Finset.sum_sub_distrib, htel_ll]
        _ ≤ ∑ n ∈ Finset.Ioc a b, (h (n - 1) - h n) :=
            Finset.sum_le_sum fun n hn ↦ sub_le_sub_right (hstep_hi n hn) _
        _ = h a - h b := htel_h
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
    have hha_le : h a ≤ 1 / Real.sqrt (a : ℝ) := by
      dsimp [h]
      have hsq_le : Real.sqrt (a : ℝ) ≤ (a : ℝ) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (a : ℝ) := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]
          exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ a))
        nlinarith [Real.mul_self_sqrt ha_pos.le]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr ha_pos) (by nlinarith [hlog_a_gt1])
    have hhb_nn : 0 ≤ h b := (hh_pos b (by omega)).le
    rw [abs_le]; constructor <;> linarith
  -- Compare `∑_{Ioc a b, n % m = r % m} Λ(n) * h n` to the prime-only sum `∑_{p prime, p % m = r % m} 1/p`
  have hpp_err : |(∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m), (1 : ℝ) / (p : ℝ)) -
      (∑ n ∈ Finset.Ioc a b, (if n % m = r % m then vonMangoldt n * h n else 0))| ≤
      10 / Real.sqrt (a : ℝ) := by
    have hprime_eq : ∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m), (1 : ℝ) / (p : ℝ) =
        ∑ n ∈ Finset.Ioc a b, (if n.Prime ∧ n % m = r % m then vonMangoldt n * h n else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      split_ifs with hp
      · have hln : Real.log (n : ℝ) ≠ 0 :=
          (lt_trans zero_lt_one (hlog_ge_one n (by have := (Finset.mem_Ioc.mp hn).1; omega))).ne'
        rw [vonMangoldt_apply_prime hp.1]; dsimp [h]; field_simp [hln]
      · rfl
    rw [hprime_eq, ← Finset.sum_sub_distrib]
    have hnonneg : ∀ n ∈ Finset.Ioc a b,
        0 ≤ (if n % m = r % m then vonMangoldt n * h n else 0) -
          (if n.Prime ∧ n % m = r % m then vonMangoldt n * h n else 0) := fun n hn ↦ by
      have hvm : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
      have hhp : 0 ≤ h n := (hh_pos n (by have := (Finset.mem_Ioc.mp hn).1; omega)).le
      split_ifs <;> simp_all
      exact mul_nonneg vonMangoldt_nonneg (hh_pos n (by omega)).le
    calc |∑ n ∈ Finset.Ioc a b,
            ((if n.Prime ∧ n % m = r % m then vonMangoldt n * h n else 0) -
             (if n % m = r % m then vonMangoldt n * h n else 0))|
        = ∑ n ∈ Finset.Ioc a b,
            ((if n % m = r % m then vonMangoldt n * h n else 0) -
             (if n.Prime ∧ n % m = r % m then vonMangoldt n * h n else 0)) := by
          rw [show (∑ n ∈ Finset.Ioc a b,
              ((if n.Prime ∧ n % m = r % m then vonMangoldt n * h n else 0) -
               (if n % m = r % m then vonMangoldt n * h n else 0))) =
            -(∑ n ∈ Finset.Ioc a b,
              ((if n % m = r % m then vonMangoldt n * h n else 0) -
               (if n.Prime ∧ n % m = r % m then vonMangoldt n * h n else 0))) by
              rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
            abs_neg, abs_of_nonneg (Finset.sum_nonneg hnonneg)]
      _ ≤ ∑ n ∈ Finset.Ioc a b,
            (if ¬ n.Prime then vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) else 0) :=
          Finset.sum_le_sum fun n hn ↦ by
            have hvm : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
            have hhp : 0 ≤ h n := (hh_pos n (by have := (Finset.mem_Ioc.mp hn).1; omega)).le
            by_cases hpr : n.Prime <;> by_cases hmod : n % m = r % m <;> simp [hpr, hmod, h]
            · ring_nf; rfl
            · exact div_nonneg hvm (mul_nonneg (Nat.cast_nonneg _)
                (Real.log_nonneg (by exact_mod_cast (by have := (Finset.mem_Ioc.mp hn).1; omega : 1 ≤ n))))
      _ ≤ 10 / Real.sqrt (a : ℝ) := sum_Ioc_vonMangoldt_proper_powers_le ha
  -- Combine the 3 errors (`6*C₁ / (log a)^A`, `10 / √a`, `1 / √a`)
  have htot_ge1 : (1 : ℝ) ≤ (m.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hll_div : |((∑ n ∈ Finset.Ioc a b, h n) -
      (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)))) / (m.totient : ℝ)| ≤
      1 / Real.sqrt (a : ℝ) := by
    rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one htot_ge1)]
    exact (div_le_self (abs_nonneg _) htot_ge1).trans hloglog_err
  rw [hsum_eq] at habel
  have htri : (∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m), (1 : ℝ) / (p : ℝ)) -
      (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) / (m.totient : ℝ) =
      ((∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m), (1 : ℝ) / (p : ℝ)) -
        (∑ n ∈ Finset.Ioc a b, (if n % m = r % m then vonMangoldt n * h n else 0))) +
      ((∑ n ∈ Finset.Ioc a b, (if n % m = r % m then vonMangoldt n * h n else 0)) -
        (∑ n ∈ Finset.Ioc a b, h n) / (m.totient : ℝ)) +
      ((∑ n ∈ Finset.Ioc a b, h n) -
        (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)))) / (m.totient : ℝ) := by ring
  rw [htri]
  set t1 := (∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m), (1 : ℝ) / (p : ℝ)) -
    (∑ n ∈ Finset.Ioc a b, (if n % m = r % m then vonMangoldt n * h n else 0))
  set t2 := (∑ n ∈ Finset.Ioc a b, (if n % m = r % m then vonMangoldt n * h n else 0)) -
    (∑ n ∈ Finset.Ioc a b, h n) / (m.totient : ℝ)
  set t3 := ((∑ n ∈ Finset.Ioc a b, h n) -
    (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)))) / (m.totient : ℝ)
  have h1 : |t1 + t2 + t3| ≤ |t1| + |t2| + |t3| :=
    (abs_add_le (t1 + t2) t3).trans (by linarith [abs_add_le t1 t2])
  have hsq_nn : 0 ≤ 1 / Real.sqrt (a : ℝ) := by positivity
  have h12 : 10 / Real.sqrt (a : ℝ) + 1 / Real.sqrt (a : ℝ) ≤ 12 / Real.sqrt (a : ℝ) := by
    rw [show 10 / Real.sqrt (a : ℝ) + 1 / Real.sqrt (a : ℝ) = 11 / Real.sqrt (a : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  linarith [h1, hpp_err, habel, hll_div, h12]

/-- Same uniform Siegel–Walfisz bound for `∑ 1 / (p - 1)` in arithmetic progressions. -/
theorem exists_sum_primes_Ioc_mod_inv_sub_one_approx (A : ℝ) (hA : 0 < A) :
    ∃ C > 0, ∀ (a b m r : ℕ), 3 ≤ a → a ≤ b → 1 ≤ m →
      (m : ℝ) ≤ (Real.log (a : ℝ)) ^ (A + 2) → Nat.Coprime r m →
      |(∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m),
          (1 : ℝ) / ((p : ℝ) - 1)) -
        (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) / (m.totient : ℝ)| ≤
        C / (Real.log (a : ℝ)) ^ A + 20 / Real.sqrt (a : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_sum_primes_Ioc_mod_inv_approx A hA
  refine ⟨C, hC_pos, fun a b m r ha hab hm hm_le hcop ↦ ?_⟩
  have hbase := hC a b m r ha hab hm hm_le hcop
  have hdiff_nn : 0 ≤
      (∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m), (1 : ℝ) / ((p : ℝ) - 1)) -
      (∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m), (1 : ℝ) / (p : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Finset.mem_filter.mp hp).2.1.two_le
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hdiff_le :
      (∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m), (1 : ℝ) / ((p : ℝ) - 1)) -
      (∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m), (1 : ℝ) / (p : ℝ)) ≤
      8 / Real.sqrt (a : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hsub : (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m) ⊆
        (Finset.Ioc a b).filter Nat.Prime := fun p hp ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
    have hsq_le : Real.sqrt (a : ℝ) ≤ (a : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (a : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ a))
      nlinarith [Real.mul_self_sqrt ha_pos.le]
    calc _ ≤ ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ by
            have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Finset.mem_filter.mp hp).2.two_le
            exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
      _ ≤ 8 / (a : ℝ) := sum_primes_Ioc_inv_sub_one_sub_inv_le (by omega)
      _ ≤ 8 / Real.sqrt (a : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr ha_pos) hsq_le
  have htri : |((∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m),
          (1 : ℝ) / ((p : ℝ) - 1)) -
        (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) / (m.totient : ℝ))| ≤
      |((∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m),
          (1 : ℝ) / ((p : ℝ) - 1)) -
        (∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m), (1 : ℝ) / (p : ℝ)))| +
      |((∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m), (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) / (m.totient : ℝ))| := by
    have := abs_add_le
      ((∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m),
          (1 : ℝ) / ((p : ℝ) - 1)) -
        (∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m), (1 : ℝ) / (p : ℝ)))
      ((∑ p ∈ (Finset.Ioc a b).filter (fun p ↦ p.Prime ∧ p % m = r % m), (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) / (m.totient : ℝ))
    simpa [sub_add_sub_cancel] using this
  rw [abs_of_nonneg hdiff_nn] at htri
  have h20 : 8 / Real.sqrt (a : ℝ) + 12 / Real.sqrt (a : ℝ) = 20 / Real.sqrt (a : ℝ) := by ring
  linarith [htri, hdiff_le, hbase, h20]

end JSP000568
