import Mathlib

/-!
# A261918: numbers which in base 5 are neither palindromes nor a sum of two palindromes

Source: https://oeis.org/A261918
Credit: @MechaVanguard

The OEIS entry carries the comment this statement formalises:

  The terms less than 20000, and conjecturally all terms, are the sum of three base 5
  palindromes.

A number is a base 5 palindrome when its base 5 digit string reads the same in both
directions; the terms are those numbers that are not palindromes and cannot be written as
a sum of two such palindromes. The conjecture says every term is a sum of three base 5
palindromes (repetitions allowed).
-/

namespace OMA.S_oeis_a261918

/-- The base 5 digits of `n`, least significant first (`Nat.digits`). -/
def digits5 (n : ℕ) : List ℕ := Nat.digits 5 n

/-- `n` is a base 5 palindrome. -/
def IsPal5 (n : ℕ) : Prop := (digits5 n).reverse = digits5 n

/-- `n` is a sum of two base 5 palindromes. -/
def IsSumOfTwoPal5 (n : ℕ) : Prop :=
  ∃ a b : ℕ, IsPal5 a ∧ IsPal5 b ∧ n = a + b

/-- The terms of A261918: neither a base 5 palindrome nor a sum of two of them. -/
def IsTerm (n : ℕ) : Prop := ¬ IsPal5 n ∧ ¬ IsSumOfTwoPal5 n

/-- A261918: every term is a sum of three base 5 palindromes (the OEIS entry notes this
holds for all terms below 20000 and conjectures it for all of them). -/
theorem main :
    ∀ n : ℕ, IsTerm n →
      ∃ a b c : ℕ, IsPal5 a ∧ IsPal5 b ∧ IsPal5 c ∧ n = a + b + c := by
  sorry

end OMA.S_oeis_a261918
