import Periodicity
import PayoffData

namespace PayoffPeriod.Example
open Subtraction

def moves := [2, 23, 25]

private def place : Bool → Bool → Nat
  | false, false => 1
  | false, true => 64
  | true, false => 4096
  | true, true => 262144

private def entry (n : Nat) (f g : Bool) : Pay :=
  let digit := (Data.packed n / place f g) % 64
  let x := (n + digit/2 - 1) / 2
  (x, n - x - digit%2)

private def profiles (p : Bool → Bool → Bool) :=
  p false false && p false true && p true false && p true true

private theorem all_profiles {p : Bool → Bool → Bool} (h : profiles p = true)
    (f g : Bool) : p f g = true := by
  simp only [profiles, Bool.and_eq_true] at h
  cases f <;> cases g <;> simp_all

private def rhs (get : Nat → Bool → Bool → Pay) (n : Nat) (f g : Bool) :=
  pick f (moves.map fun s => if 0 < s ∧ s ≤ n then takePay s (get (n-s) g f) else (0,0))

private def rowOK (n : Nat) := profiles fun f g => decide (entry n f g = rhs entry n f g)

private def blockOK (b : Nat) := (List.range 25).all fun j =>
  decide (1105 ≤ 25*b+j) || rowOK (25*b+j)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem blocks_valid (b : Nat) (hb : b < 45) : blockOK b = true := by
  iterate 45
    cases b
    · decide
    rename_i b
  omega

private theorem rows_valid (n : Nat) (hn : n < 1105) : rowOK n = true := by
  have checked := List.all_eq_true.mp (blocks_valid (n/25) (by omega))
    (n%25) (List.mem_range.mpr (by omega))
  simpa only [Nat.div_add_mod, decide_eq_false (by omega : ¬1105 ≤ n), Bool.false_or] using checked

private theorem correct (n : Nat) (bound : n < 1105) (f g : Bool) :
    evaluate moves f g n = entry n f g := by
  induction n using Nat.strongRecOn generalizing f g with
  | ind n ih =>
    have e := all_profiles (rows_valid n bound) f g
    have row : entry n f g = rhs entry n f g := of_decide_eq_true e
    rw [row, evaluate]
    apply congrArg (pick f)
    apply List.map_congr_left
    intro s _
    by_cases ok : 0 < s ∧ s ≤ n
    · simp [ok, ih (n-s) (by obtain ⟨_,_⟩ := ok; omega) (by omega)]
    · simp [ok]

set_option maxRecDepth 60000 in
private theorem seed_check : (List.range 25).all (fun j => profiles fun f g =>
    decide (entry (1030+j+50) f g = shift 25 (entry (1030+j) f g))) = true := by decide

theorem affine_example (n : Nat) (hn : 1030 ≤ n) (f g : Bool) :
    evaluate moves f g (n+50) = shift 25 (evaluate moves f g n) := by
  apply propagate (a := 1030) (M := 25) (by decide : moves ≠ [])
    (by intro s hs; simp [moves] at hs; omega) _ n hn f g
  intro j hj u v
  rw [correct _ (by omega), correct _ (by omega)]
  exact of_decide_eq_true (all_profiles (List.all_eq_true.mp seed_check j (List.mem_range.mpr hj)) u v)

def D := discrepancy moves true true false false

theorem repeats50 : Repeats D 1030 50 := by
  intro n hn
  simp [D, discrepancy, affine_example n hn, shift] <;> omega

/-- The tail word; its argument is a residue in the range 0,...,49. -/
def word (r : Nat) : Int × Int :=
  if 4 ≤ r ∧ r ≤ 24 ∧ r % 2 = 0 then (0,1)
  else if 29 ≤ r ∧ r ≤ 49 ∧ r % 2 = 1 then (1,0)
  else (0,0)

private def tabDiff (n : Nat) : Int × Int :=
  let a := entry n false false
  let f := entry n true true
  ((f.1 : Int)-a.1, (f.2 : Int)-a.2)

private theorem readDiff (n : Nat) (hn : n < 1105) : D n = tabDiff n := by
  simp [D, discrepancy, tabDiff, correct n hn]

set_option maxRecDepth 60000 in
private theorem word_check : (List.range 50).all (fun j =>
    decide (tabDiff (1030+j) = word ((1030+j)%50))) = true := by decide

theorem tail_word (n : Nat) (hn : 1030 ≤ n) : D n = word (n%50) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases first : n < 1080
    · have ck := List.all_eq_true.mp word_check (n-1030) (List.mem_range.mpr (by omega))
      have e := of_decide_eq_true ck
      rw [show 1030+(n-1030) = n by omega] at e
      exact (readDiff n (by omega)).trans e
    · have eq := repeats50 (n-50) (by omega)
      rw [show n-50+50=n by omega] at eq
      rw [eq, ih (n-50) (by omega) (by omega)]
      congr 1
      omega

set_option maxRecDepth 60000 in
theorem boundary : D 1029 = (0,0) ∧ D 1079 = (1,0) := by
  rw [readDiff 1029 (by decide), readDiff 1079 (by decide)]
  decide

set_option maxRecDepth 60000 in
theorem printed_rows :
    [1029,1030,1054,1079,1080].map (fun n =>
      (evaluate moves false false n, evaluate moves true true n)) =
      [((525,503),(525,503)), ((525,505),(525,505)), ((528,525),(528,526)),
       ((550,528),(551,528)), ((550,530),(550,530))] := by
  simp only [List.map_cons, List.map_nil, correct 1029 (by decide),
    correct 1030 (by decide), correct 1054 (by decide), correct 1079 (by decide),
    correct 1080 (by decide)]
  decide

private theorem cyclic_word : ∀ r : Fin 50,
    (List.range 50).all (fun j => decide (word ((1030+j+r.val)%50) = word ((1030+j)%50))) = true →
    r.val = 0 := by decide

theorem period_divides (p : Nat) (hp : ∃ b, Repeats D b p) : 50 ∣ p := by
  have test := (period_test (by decide : 0 < 50) repeats50 p).mp hp
  apply Nat.dvd_of_mod_eq_zero
  apply cyclic_word ⟨p%50, Nat.mod_lt _ (by decide)⟩
  apply List.all_eq_true.mpr
  intro j hj
  have row := test j (List.mem_range.mp hj)
  rw [tail_word _ (by omega), tail_word _ (by omega)] at row
  apply decide_eq_true
  simpa [Nat.add_mod] using row

/-- A mismatch immediately before the onset rules out every positive period
    starting earlier, including periods different from the one tested. -/
theorem obstruction {α : Type} {w : Nat → α} {a n p q : Nat} (atEnd : n+1 = a)
    (law : Repeats w a q) (fail : w (n+q) ≠ w n) {b : Nat}
    (other : Repeats w b p) (hp : 0 < p) : a ≤ b := by
  apply Nat.le_of_not_gt
  intro early
  have e := law (n+p) (by omega)
  rw [show n+p+q = n+q+p by omega, other (n+q) (by omega), other n (by omega)] at e
  exact fail e

theorem earliest (b p : Nat) (hp : 0 < p) (law : Repeats D b p) : 1030 ≤ b := by
  apply obstruction (n := 1029) (by decide) repeats50 _ law hp
  change D 1079 ≠ D 1029
  rw [boundary.1, boundary.2]
  decide

end PayoffPeriod.Example
