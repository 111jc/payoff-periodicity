import Family

open PayoffPeriod PayoffPeriod.Example
#print axioms guarantees
#print axioms symbol_spec
#print axioms propagate
#print axioms affine_period
#print axioms discrepancy_period
#print axioms max_only
#print axioms bounded_period_test
#print axioms dilation
#print axioms affine_example
#print axioms printed_rows
#print axioms tail_word
#print axioms earliest
#print axioms period_divides
#print axioms exact_family

-- A second spelling of the two headline statements ties the public mathematical
-- formulas and the ordered lists of steps directly to the proved definitions.
example (S : List Nat) (m M : Nat) (hm : m ∈ S) (hp : 0 < m)
    (hs : ∀ s ∈ S, 0 < s ∧ s ≤ M) :
    ∃ a d : Nat, 0 < d ∧ a + 2*d ≤ (m*(M+2*m-1))^(4*M) ∧
      ∀ h ≥ a, ∀ f g, Subtraction.evaluate S f g (h+2*d) =
        ((Subtraction.evaluate S f g h).1+d, (Subtraction.evaluate S f g h).2+d) := by
  simpa [windowBound, alphabet, Nat.pow_mul, shift, show M+2*(m-1)+1=M+2*m-1 by omega]
    using affine_period hm hp hs

example (k : Nat) (hk : 0 < k) :
    let w := discrepancy [2*k,23*k,25*k] true true false false
    (∀ h ≥ 1030*k, w (h+50*k) = w h) ∧
    ∀ a p : Nat, 0 < p → (∀ h ≥ a, w (h+p) = w h) → 1030*k ≤ a ∧ 50*k ∣ p := by
  simpa [scaledDifference, moves, Nat.mul_comm k, Repeats] using exact_family k hk
