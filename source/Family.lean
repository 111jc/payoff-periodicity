import Examples

namespace PayoffPeriod.Example
open Subtraction

def scaledDifference (k : Nat) := discrepancy (moves.map (k*·)) true true false false
private def times (k : Nat) (v : Int × Int) : Int × Int := ((k : Int)*v.1, (k : Int)*v.2)

private theorem cancel {k : Nat} (hk : 0 < k) {v w : Int × Int}
    (e : times k v = times k w) : v = w := by
  have nz : (k : Int) ≠ 0 := by omega
  exact Prod.ext (Int.eq_of_mul_eq_mul_left nz (congrArg Prod.fst e))
    (Int.eq_of_mul_eq_mul_left nz (congrArg Prod.snd e))

theorem block {k : Nat} (hk : 0 < k) (n r : Nat) (hr : r < k) :
    scaledDifference k (k*n+r) = times k (D n) := by
  simp [scaledDifference, D, discrepancy, dilation moves hk r hr, scale, times, Int.mul_sub]

theorem scaled_period {k : Nat} (hk : 0 < k) : Repeats (scaledDifference k) (1030*k) (50*k) := by
  intro n hn
  have cut : 1030 ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr hn
  have r := Nat.mod_lt n hk
  have eq := Nat.div_add_mod n k
  calc
    scaledDifference k (n+50*k) =
      scaledDifference k (k*(n/k+50)+n%k) := by rw [Nat.mul_add, Nat.mul_comm k 50]; congr 1; omega
    _ = times k (D (n/k+50)) := block hk _ _ r
    _ = times k (D (n/k)) := congrArg (times k) (repeats50 _ cut)
    _ = scaledDifference k n := (eq ▸ block hk (n/k) (n%k) r).symm

theorem scaled_earliest {k b p : Nat} (hk : 0 < k) (hp : 0 < p)
    (law : Repeats (scaledDifference k) b p) : 1030*k ≤ b := by
  let last := k*1029+(k-1)
  apply obstruction (n := last) (by dsimp [last]; omega) (scaled_period hk) _ law hp
  have hr : k-1 < k := by omega
  have eq : last + 50*k = k*1079+(k-1) := by dsimp [last]; omega
  rw [eq, block hk 1079 _ hr]
  change times k (D 1079) ≠ scaledDifference k (k*1029+(k-1))
  rw [block hk 1029 _ hr]
  intro h
  have bad := cancel hk h
  rw [boundary.1, boundary.2] at bad
  contradiction

/-- Every eventual period of the dilated example is a multiple of 50k.
    Looking at two offsets of the same k-block rules out periods that cut blocks. -/
theorem scaled_divisibility {k b p : Nat} (hk : 0 < k)
    (law : Repeats (scaledDifference k) b p) : (50*k) ∣ p := by
  let q := p/k
  let r := p%k
  have hr : r < k := Nat.mod_lt _ hk
  have decomp : k*q+r=p := Nat.div_add_mod _ _
  have big (n : Nat) (hn : b ≤ n) : b ≤ k*n := by
    have le := Nat.mul_le_mul_right n (show 1 ≤ k by omega)
    simp only [Nat.one_mul] at le
    omega
  have lawQ : Repeats D b q := by
    intro n hn
    have e := law (k*n+0) (by have := big n hn; omega)
    rw [show k*n+0+p=k*(n+q)+r by rw [Nat.mul_add]; omega,
      block hk _ _ hr, block hk n 0 hk] at e
    exact cancel hk e
  have div := period_divides q ⟨b,lawQ⟩
  have er : r = 0 := by
    by_cases zero : r = 0
    · exact zero
    · have off : k-r < k := by omega
      have lawQ' : Repeats D b (q+1) := by
        intro n hn
        have e := law (k*n+(k-r)) (by have := big n hn; omega)
        rw [show k*n+(k-r)+p = k*(n+(q+1))+0 by simp only [Nat.mul_add, Nat.mul_one]; omega,
          block hk _ 0 hk, block hk n _ off] at e
        exact cancel hk e
      have div' := period_divides (q+1) ⟨b,lawQ'⟩
      omega
  obtain ⟨t,ht⟩ := div
  refine ⟨t,?_⟩
  rw [er, Nat.add_zero, ht] at decomp
  rw [← decomp, ← Nat.mul_assoc, Nat.mul_comm k 50]

theorem exact_family (k : Nat) (hk : 0 < k) :
    Repeats (scaledDifference k) (1030*k) (50*k) ∧
    ∀ b p, 0 < p → Repeats (scaledDifference k) b p → 1030*k ≤ b ∧ (50*k) ∣ p := by
  exact ⟨scaled_period hk, fun _ _ hp h => ⟨scaled_earliest hk hp h, scaled_divisibility hk h⟩⟩

end PayoffPeriod.Example
