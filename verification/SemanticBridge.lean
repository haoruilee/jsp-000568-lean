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
public import Solution

@[expose] public section

/-!
# Semantic Bridge for JSP-000568 / Erdős Problem #697

Unfolded pure-Mathlib restatements of `Erdos697.erdos_697.parts.i` and
`Erdos697.erdos_697.parts.ii` using only `Finset.range`, `Finset.filter`, and `Filter.Tendsto`.
-/

open Filter Real
open scoped Topology

namespace JSP000568Bridge

open Classical in
private lemma partialDensity_eq_card_div (S : Set ℕ) (b : ℕ) :
    S.partialDensity Set.univ b =
      (((Finset.range b).filter (fun n ↦ n ∈ S)).card : ℝ) / (b : ℝ) := by
  dsimp [Set.partialDensity]
  have hnum : (S ∩ Set.univ) ∩ Set.Iio b =
      (((Finset.range b).filter (fun n ↦ n ∈ S) : Finset ℕ) : Set ℕ) := by
    ext n; simp [Set.mem_Iio, Finset.mem_range, and_comm]
  have hden : (Set.univ ∩ Set.Iio b : Set ℕ) = ((Finset.range b : Finset ℕ) : Set ℕ) := by
    ext n; simp
  rw [hnum, hden, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]

open Classical in
/-- Unfolded pure-Mathlib form of `Erdos697.erdos_697.parts.i`. -/
theorem erdos_697_part_i_unfolded {α : ℝ} (hα : α < 1 / log (2 : ℝ)) :
    Tendsto (fun m : ℕ ↦ Erdos697.δ m α) atTop (𝓝 0) ∧
    ∀ m : ℕ, Tendsto (fun b : ℕ ↦
      (((Finset.range b).filter (fun n ↦ ∃ d : ℕ, d % m = 1 % m ∧
        1 < (d : ℝ) ∧ (d : ℝ) < exp ((m : ℝ) ^ α) ∧ d ∣ n)).card : ℝ) / (b : ℝ))
      atTop (𝓝 (Erdos697.δ m α)) := by
  refine ⟨Erdos697.erdos_697.parts.i hα, fun m ↦ ?_⟩
  have h := Erdos697.hasDensity_δ m α
  change Tendsto (fun b : ℕ ↦
    ({n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n}).partialDensity
      Set.univ b) atTop (𝓝 (Erdos697.δ m α)) at h
  refine h.congr fun b ↦ ?_
  rw [partialDensity_eq_card_div]
  refine congrArg (fun k : ℕ ↦ (k : ℝ) / (b : ℝ)) (congrArg Finset.card ?_)
  ext n; simp [Nat.ModEq, Set.mem_Ioo, and_assoc]

open Classical in
/-- Unfolded pure-Mathlib form of `Erdos697.erdos_697.parts.ii`. -/
theorem erdos_697_part_ii_unfolded {α : ℝ} (hα : 1 / log (2 : ℝ) < α) :
    Tendsto (fun m : ℕ ↦ Erdos697.δ m α) atTop (𝓝 1) ∧
    ∀ m : ℕ, Tendsto (fun b : ℕ ↦
      (((Finset.range b).filter (fun n ↦ ∃ d : ℕ, d % m = 1 % m ∧
        1 < (d : ℝ) ∧ (d : ℝ) < exp ((m : ℝ) ^ α) ∧ d ∣ n)).card : ℝ) / (b : ℝ))
      atTop (𝓝 (Erdos697.δ m α)) := by
  refine ⟨Erdos697.erdos_697.parts.ii hα, fun m ↦ ?_⟩
  have h := Erdos697.hasDensity_δ m α
  change Tendsto (fun b : ℕ ↦
    ({n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n}).partialDensity
      Set.univ b) atTop (𝓝 (Erdos697.δ m α)) at h
  refine h.congr fun b ↦ ?_
  rw [partialDensity_eq_card_div]
  refine congrArg (fun k : ℕ ↦ (k : ℝ) / (b : ℝ)) (congrArg Finset.card ?_)
  ext n; simp [Nat.ModEq, Set.mem_Ioo, and_assoc]

end JSP000568Bridge
