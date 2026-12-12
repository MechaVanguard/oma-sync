import FormalConjectures.Wikipedia.Mills

/-!
# Mills' theorem: the short-interval input and the construction

`Mills.exists'` says that some real `A > 1` has `⌊A ^ 3 ^ n⌋` prime for every `n`. The proof
has two independent halves.

* **Prime gaps.** One needs a bound on prime gaps near `x` that is much better than Bertrand's
  postulate: some `θ < 1` such that every large `x` has a prime within `x ^ θ`. This is the
  Baker–Harman–Pintz theorem with `θ = 0.525`. It is pure number theory and uses nothing about
  the construction below.

* **The construction.** Given such a `θ`, take the least prime above `x ^ 3` at each stage; the
  resulting sequence has `p (n+1) ≤ p n ^ 3 + p n ^ (3 θ)`, so the two sequences
  `p n ^ (3 ^ -n)` and `(p n + 1) ^ (3 ^ -n)` converge to the same `A`, and squeezing gives
  `p n = ⌊A ^ 3 ^ n⌋`.

Neither half mentions the other, and a bound on prime gaps says nothing about prime-representing
constants, so the two obligations are separate.
-/

namespace OMA.R_Mills_exists_prime_R1

open Filter
open scoped Topology

/-- Prime gaps of size `x ^ θ` for some `θ < 1`: every sufficiently large `x` lies within
`x ^ θ` below a prime. -/
def H1 : Prop :=
  ∃ θ : ℝ, θ < 1 ∧
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x + x ^ θ

/-- The construction: from any such prime-gap bound, build a real `A > 1` whose floors are prime. -/
def H2 : Prop :=
  ∀ θ : ℝ, θ < 1 →
    (∀ᶠ x : ℝ in atTop, ∃ p : ℕ, Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x + x ^ θ) →
    ∃ A > 1, Mills.IsMills A

theorem main : H1 → H2 → type_of% @Mills.exists' := by
  intro h1 h2
  obtain ⟨θ, hθ, hgap⟩ := h1
  exact h2 θ hθ hgap

end OMA.R_Mills_exists_prime_R1
