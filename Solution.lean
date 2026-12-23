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
import JSP000568

@[expose] public section

/-!
# JSP-000568 / Erdős Problem #697 (Palomar Solution)

Exact statements matching `Challenge.lean` and `FormalConjectures/ErdosProblems/697.lean` in
`google-deepmind/formal-conjectures`, with `Set.partialDensity` and `Set.HasDensity`
reproduced verbatim from `FormalConjecturesForMathlib/Data/Set/Density.lean`.
-/

open Filter Set Real
open scoped Topology

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
A set `S` in an order `β` where all intervals bounded above are finite is said to have
density `α : ℝ` (relative to a set `A`) if the proportion of `x ∈ S` such that `x < n`
in `A` tends to `α` as `n → ∞`.

When `β = ℕ` this by default defines the natural density of a set
(i.e., relative to all of `ℕ`).
-/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Erdos697

/-- For each $m$ and $\alpha$, the density of the set of integers which are divisible by
some $d \equiv 1 \pmod{m}$ with $1 < d < \exp (m ^ \alpha)$ exists. -/
theorem density_exists (m : ℕ) (α : ℝ) : ∃ δ, HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ :=
  JSP000568.density_exists_proof m α

/-- For each $m$ and $\alpha$, $\delta (m, \alpha)$ is the density of the set of integers which are
divisible by some $d \equiv 1 \pmod{m}$ with $1 < d < exp (m ^ \alpha)$.

The density exists by `density_exists`. It is chosen with `Classical.epsilon` rather than from
the proof of `density_exists`, so that statements about `δ` do not depend on that proof. -/
noncomputable def δ (m : ℕ) (α : ℝ) : ℝ :=
  Classical.epsilon fun δ ↦ HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ

/-- `δ m α` is the density of the set in `density_exists`. -/
theorem hasDensity_δ (m : ℕ) (α : ℝ) : HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} (δ m α) :=
  Classical.epsilon_spec (density_exists m α)

/-- $\delta < \frac{m ^ \alpha + 1}{m}$. This shows that
$lim_{m\rightarrow\infty} \delta (m, \alpha) = 0$ for $\alpha < 1$.
At $m = 0$, both sides are 0, so the strict bound requires $m > 0$. -/
theorem erdos_697.variants.delta_lt (m : ℕ) (α : ℝ) (hm : 0 < m) : δ m α < (m ^ α + 1) / m := by
  have heq : δ m α = JSP000568.deltaVal m α :=
    tendsto_nhds_unique (hasDensity_δ m α) (JSP000568.hasDensity_deltaVal m α)
  rw [heq]
  exact JSP000568.delta_lt_proof m α hm

/-- Let $\beta = \frac{1}{\log 2}$. Then $lim_{m\rightarrow\infty} \delta (m, \alpha) = 0$ if
$\alpha < \beta$. This is proved in [Ha92]. -/
theorem erdos_697.parts.i {α : ℝ} (hα : α < 1 / log (2 : ℝ)) : Tendsto (δ · α) atTop (𝓝 0) := by
  have heq : (δ · α) = (JSP000568.deltaVal · α) := funext fun m ↦
    tendsto_nhds_unique (hasDensity_δ m α) (JSP000568.hasDensity_deltaVal m α)
  rw [heq]
  exact JSP000568.erdos_697_part_i_proof hα

/-- $lim_{m\rightarrow\infty} \delta (m, \alpha) = 1$ if $\beta < \alpha$.
This is proved in [Ha92]. -/
theorem erdos_697.parts.ii {α : ℝ} (hα : 1 / log (2 : ℝ) < α) : Tendsto (δ · α) atTop (𝓝 1) := by
  have heq : (δ · α) = (JSP000568.deltaVal · α) := funext fun m ↦
    tendsto_nhds_unique (hasDensity_δ m α) (JSP000568.hasDensity_deltaVal m α)
  rw [heq]
  exact JSP000568.erdos_697_part_ii_proof hα

end Erdos697
