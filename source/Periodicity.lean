import Discrepancy

/-! A finite-state proof for the four self-interest subtraction profiles.
    Lean 4.19.0, using only the standard library. -/
namespace PayoffPeriod
open Subtraction

private theorem largest {P : Nat → Prop} (N : Nat) (ex : ∃ s, s ≤ N ∧ P s) :
    ∃ t, P t ∧ ∀ s, s ≤ N → P s → s ≤ t := by
  induction N with
  | zero =>
    obtain ⟨s, hs, hp⟩ := ex
    exact ⟨s, hp, fun _ h _ => by omega⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1, h, fun _ hn _ => hn⟩
    · obtain ⟨s, hs, hp⟩ := ex
      have small (x) (hx : x ≤ n+1) (ok : P x) : x ≤ n := by
        by_cases e : x = n+1
        · exact False.elim (h (e ▸ ok))
        · omega
      obtain ⟨t, ht, hmax⟩ := ih ⟨s, small s hs hp, hp⟩
      exact ⟨t, ht, fun x hx ok => hmax x (small x hx ok) ok⟩

/-- Two one-sided guarantees hold even if ties between own-payoff maximizers
    are resolved differently at every occurrence. -/
theorem guarantees {S : List Nat} {n m : Nat} {p : Pay}
    (hm : m ∈ S) (pos : 0 < m) (play : Outcome S n p) :
    n ≤ 2*p.1 + (m-1) ∧
    ∀ K, (∀ s, Legal S n s → s ≤ K) → n ≤ 2*p.2 + (m-1) + K := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    cases play with
    | stop noMove =>
      have h : n < m := Nat.lt_of_not_ge fun ge => noMove m ⟨hm, pos, ge⟩
      constructor
      · dsimp; omega
      · intro K _; dsimp; omega
    | @play _ s hs v sub best =>
      have child (t) (ht : Legal S n t) :=
        ih (n-t) (by have := ht.2.1; have := ht.2.2; omega) (sub t ht)
      obtain ⟨t, ht, hmax⟩ := largest (P := Legal S n) n ⟨s, hs.2.2, hs⟩
      have cap (k) (hk : Legal S (n-t) k) : k ≤ t :=
        hmax k (by have := hk.2.2; omega) ⟨hk.1, hk.2.1, by have := hk.2.2; omega⟩
      have lo := (child t ht).2 t cap
      have hi := (child s hs).1
      have opt := best t ht
      have fit := ht.2.2
      have fit' := hs.2.2
      constructor
      · dsimp [takePay]; omega
      · intro K upper
        have := upper s hs
        dsimp [takePay]; omega

def centered (m n : Nat) (p : Pay) : Nat := 2*p.1 + (m-1) - n
def remainder (n : Nat) (p : Pay) : Nat := n - (p.1 + p.2)
def alphabet (m M : Nat) := m * (M + 2*(m-1) + 1)
def symbol (m n : Nat) (p : Pay) := m * centered m n p + remainder n p

theorem symbol_spec {S n m M p} (hm : m ∈ S) (pos : 0 < m)
    (upper : ∀ s ∈ S, s ≤ M) (play : Outcome S n p) :
    2*p.1 + (m-1) = n + centered m n p ∧
    p.1 + p.2 + remainder n p = n ∧ remainder n p < m ∧
    centered m n p ≤ M + 2*(m-1) ∧ symbol m n p < alphabet m M := by
  obtain ⟨r, hr, total⟩ := total_residue play
  have small := residue_lt hr hm pos
  obtain ⟨left, right⟩ := guarantees hm pos play
  have right' := right M fun s hs => upper s hs.1
  have ce : centered m n p ≤ M + 2*(m-1) := by unfold centered; omega
  have re : remainder n p < m := by unfold remainder; omega
  have mul := Nat.mul_le_mul_left m (show centered m n p + 1 ≤ M+2*(m-1)+1 by omega)
  rw [Nat.mul_succ] at mul
  refine ⟨by unfold centered; omega, by unfold remainder; omega, re, ce, ?_⟩
  unfold symbol alphabet
  omega

def shift (d : Nat) (p : Pay) : Pay := (p.1+d, p.2+d)

private theorem better_shift (f : Bool) (d : Nat) (p q : Pay) :
    better f (shift d p) (shift d q) = shift d (better f p q) := by
  simp only [better, shift, gt_iff_lt, Nat.add_lt_add_iff_right, ge_iff_le,
    Nat.add_le_add_iff_right]
  split <;> try rfl
  split <;> try rfl
  split <;> split <;> rfl

private theorem pick_shift (f : Bool) (d : Nat) (l : List Pay)
    (nonempty : l ≠ []) (pos : ∀ p ∈ l, 0 < p.1) :
    pick f (l.map (shift d)) = shift d (pick f l) := by
  induction l with
  | nil => contradiction
  | cons p ps ih =>
    cases ps with
    | nil =>
      have hp := pos p (by simp)
      have hs : 0 < p.1+d := by omega
      simp [pick, better, shift, hp, hs]
    | cons q qs =>
      change better f (shift d p) (pick f ((q::qs).map (shift d))) =
        shift d (better f p (pick f (q::qs)))
      rw [ih (by simp) (fun x hx => pos x (List.mem_cons_of_mem _ hx)), better_shift]

private theorem full_step {S : List Nat} {n : Nat} (f g : Bool)
    (all : ∀ s ∈ S, 0 < s ∧ s ≤ n) :
    evaluate S f g n = pick f (S.map fun s => takePay s (evaluate S g f (n-s))) := by
  conv => lhs; rw [evaluate]
  apply congrArg (pick f)
  apply List.map_congr_left
  intro s hs
  simp [all s hs]

/-- An initial window of M translated payoff rows certifies the entire tail. -/
theorem propagate {S : List Nat} {M a p d : Nat} (nonempty : S ≠ [])
    (moves : ∀ s ∈ S, 0 < s ∧ s ≤ M)
    (seed : ∀ j < M, ∀ f g, evaluate S f g (a+j+p) = shift d (evaluate S f g (a+j))) :
    ∀ n ≥ a, ∀ f g, evaluate S f g (n+p) = shift d (evaluate S f g n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn f g
    by_cases small : n < a+M
    · simpa [show a+(n-a) = n by omega] using seed (n-a) (by omega) f g
    have full (s) (hs : s ∈ S) := moves s hs
    rw [full_step f g (fun s hs => ⟨(full s hs).1, by have := (full s hs).2; omega⟩),
        full_step f g (n := n) (fun s hs => ⟨(full s hs).1, by have := (full s hs).2; omega⟩)]
    let offer := fun s => takePay s (evaluate S g f (n-s))
    have point (s) (hs : s ∈ S) :
        takePay s (evaluate S g f (n+p-s)) = shift d (offer s) := by
      obtain ⟨positive, cap⟩ := full s hs
      rw [show n+p-s = (n-s)+p by omega, ih (n-s) (by omega) (by omega) g f]
      simp [takePay, shift, offer, Nat.add_assoc]
    calc
      _ = pick f ((S.map offer).map (shift d)) := by
        apply congrArg (pick f)
        rw [List.map_map]
        exact List.map_congr_left point
      _ = _ := by
        apply pick_shift
        · simpa using nonempty
        · intro v hv
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
          have := (full s hs).1
          dsimp [offer, takePay]; omega

private theorem radix_inj {k u v x y : Nat} (hx : x < k) (hy : y < k)
    (e : k*u+x = k*v+y) : u = v ∧ x = y := by
  have h := congrArg (· / k) e
  have kpos : 0 < k := by omega
  simp only [Nat.mul_add_div kpos, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, Nat.add_zero] at h
  exact ⟨h, by simpa [h] using e⟩

private def pack (k : Nat) (digits : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => k * pack k digits n + digits n

private theorem pack_lt {k : Nat} (digits : Nat → Nat) (n : Nat)
    (bound : ∀ i < n, digits i < k) : pack k digits n < k^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have p := ih (fun i hi => bound i (by omega))
    have q := bound n (by omega)
    have h := Nat.mul_le_mul_left k (show pack k digits n + 1 ≤ k^n by omega)
    rw [Nat.mul_succ] at h
    rw [pack, Nat.pow_succ, Nat.mul_comm (k^n) k]
    omega

private theorem unpack {k : Nat} (u v : Nat → Nat) (n : Nat)
    (bu : ∀ i < n, u i < k) (bv : ∀ i < n, v i < k)
    (e : pack k u n = pack k v n) : ∀ i < n, u i = v i := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨prev, last⟩ := radix_inj (bu n (by omega)) (bv n (by omega)) e
    intro i hi
    by_cases h : i = n
    · simpa [h] using last
    · exact ih (fun j hj => bu j (by omega)) (fun j hj => bv j (by omega)) prev i (by omega)

private theorem collision (B : Nat) (f : Nat → Nat) (bound : ∀ i ≤ B, f i < B) :
    ∃ i j, i < j ∧ j ≤ B ∧ f i = f j := by
  induction B generalizing f with
  | zero => have := bound 0 (by omega); omega
  | succ b ih =>
    by_cases hit : ∃ i, i ≤ b ∧ f i = f (b+1)
    · obtain ⟨i, hi, e⟩ := hit
      exact ⟨i, b+1, by omega, by omega, e⟩
    have miss (i) (hi : i ≤ b) : f i ≠ f (b+1) := fun h => hit ⟨i, hi, h⟩
    let squash := fun x : Nat => if x < f (b+1) then x else x-1
    have bound' (i) (hi : i ≤ b) : squash (f i) < b := by
      have := bound i (by omega)
      have := bound (b+1) (by omega)
      have := miss i hi
      unfold squash; split <;> omega
    obtain ⟨i, j, hij, hj, eq⟩ := ih (fun i => squash (f i)) bound'
    refine ⟨i, j, hij, by omega, ?_⟩
    have := miss i (by omega)
    have := miss j hj
    dsimp [squash] at eq
    split at eq <;> split at eq <;> omega

def windowBound (m M : Nat) := (alphabet m M ^ 4) ^ M

private def mover (q : Nat) : Bool := decide (q % 2 = 1)
private def other (q : Nat) : Bool := decide (q / 2 = 1)

/-- One common even period translates the exact payoffs under all four
    fixed profiles. The end of the first repeated window-start pair is bounded. -/
theorem affine_period {S : List Nat} {m M : Nat}
    (hm : m ∈ S) (pos : 0 < m) (moves : ∀ s ∈ S, 0 < s ∧ s ≤ M) :
    ∃ a d, 0 < d ∧ a + 2*d ≤ windowBound m M ∧
      ∀ n ≥ a, ∀ f g, evaluate S f g (n+2*d) = shift d (evaluate S f g n) := by
  have spec (n : Nat) (f g : Bool) :=
    symbol_spec hm pos (fun s hs => (moves s hs).2) (evaluate_outcome S f g n)
  let digit := fun n q => symbol m n (evaluate S (mover q) (other q) n)
  have db (n q : Nat) : digit n q < alphabet m M := (spec n (mover q) (other q)).2.2.2.2
  let row := fun n => pack (alphabet m M) (digit n) 4
  have rb (n) : row n < (alphabet m M)^4 := pack_lt _ 4 fun q _ => db n q
  let code := fun a => pack ((alphabet m M)^4) (fun j => row (a+j)) M
  have wb (a) : code a < windowBound m M := pack_lt _ M fun j _ => rb (a+j)
  obtain ⟨a,b,hab,bb,eq⟩ := collision (windowBound m M) code (fun i _ => wb i)
  have rows := unpack _ _ M (fun j _ => rb (a+j)) (fun j _ => rb (b+j)) eq
  have syms (j) (hj : j < M) (f g : Bool) :
      symbol m (a+j) (evaluate S f g (a+j)) = symbol m (b+j) (evaluate S f g (b+j)) := by
    have ds := unpack _ _ 4 (fun q _ => db (a+j) q) (fun q _ => db (b+j) q) (rows j hj)
    cases f <;> cases g
    · exact ds 0 (by decide)
    · exact ds 2 (by decide)
    · exact ds 1 (by decide)
    · exact ds 3 (by decide)
  have compare (j) (hj : j < M) (f g : Bool) :
      2*(evaluate S f g (b+j)).1 + a = 2*(evaluate S f g (a+j)).1 + b ∧
      2*(evaluate S f g (b+j)).2 + a = 2*(evaluate S f g (a+j)).2 + b := by
    obtain ⟨u, t, r, _⟩ := spec (a+j) f g
    obtain ⟨v, w, s, _⟩ := spec (b+j) f g
    obtain ⟨ec, er⟩ := radix_inj r s (syms j hj f g)
    constructor <;> omega
  have Mpos := (moves m hm).2
  have first := (compare 0 (by omega) false false).1
  let d := (b-a)/2
  have length : b = a+2*d := by dsimp [d]; omega
  refine ⟨a,d, by omega, by omega, ?_⟩
  apply propagate (S := S) (M := M) (by intro h; simp [h] at hm) moves
  intro j hj f g
  have c := compare j hj f g
  rw [show a+j+2*d = b+j by omega]
  apply Prod.ext <;> dsimp [shift] <;> omega

def discrepancy (S : List Nat) (f g u v : Bool) (n : Nat) : Int × Int :=
  let p := evaluate S f g n
  let q := evaluate S u v n
  ((p.1 : Int) - q.1, (p.2 : Int) - q.2)

theorem discrepancy_period {S : List Nat} {m M : Nat}
    (hm : m ∈ S) (pos : 0 < m) (moves : ∀ s ∈ S, 0 < s ∧ s ≤ M) :
    ∃ a d, 0 < d ∧ a+2*d ≤ windowBound m M ∧ ∀ n ≥ a, ∀ f g u v,
      discrepancy S f g u v (n+2*d) = discrepancy S f g u v n := by
  obtain ⟨a,d,hd,hb,law⟩ := affine_period hm pos moves
  refine ⟨a,d,hd,hb,?_⟩
  intro n hn f g u v
  simp [discrepancy, law n hn, shift] <;> omega

theorem max_only {S : List Nat} {M : Nat} (hM : M ∈ S) (pos : 0 < M)
    (moves : ∀ s ∈ S, 0 < s ∧ s ≤ M) :
    ∃ a d, 0 < d ∧ a+2*d ≤ ((M*(3*M-1))^4)^M ∧ ∀ n ≥ a, ∀ f g u v,
      discrepancy S f g u v (n+2*d) = discrepancy S f g u v n := by
  simpa [windowBound, alphabet, show M+2*(M-1)+1 = 3*M-1 by omega] using
    discrepancy_period hM pos moves

def Repeats {α : Type} (w : Nat → α) (a p : Nat) := ∀ n ≥ a, w (n+p) = w n

theorem repeats_iterate {α : Type} {w : Nat → α} {a p : Nat} (law : Repeats w a p)
    (n : Nat) (hn : a ≤ n) (k : Nat) : w (n+k*p) = w n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, law (n+k*p) (by omega), ih]

/-- Once one cycle is known, an eventual test period already applies on the
    first full cycle, even when its purported onset was much later. -/
theorem period_test {α : Type} {w : Nat → α} {a q : Nat} (positive : 0 < q)
    (law : Repeats w a q) (p : Nat) :
    (∃ b, Repeats w b p) ↔ ∀ j < q, w (a+j+p) = w (a+j) := by
  constructor
  · rintro ⟨b, hb⟩ j _
    have big : b ≤ b*q := by
      simpa using Nat.mul_le_mul_left b (show 1 ≤ q by omega)
    have e := hb (a+j+b*q) (by omega)
    rw [show a+j+b*q+p = (a+j+p)+b*q by omega,
      repeats_iterate law (a+j+p) (by omega) b, repeats_iterate law (a+j) (by omega) b] at e
    exact e
  · intro finite
    refine ⟨a, ?_⟩
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases small : n < a+q
      · simpa [show a+(n-a) = n by omega] using finite (n-a) (by omega)
      · have right := law (n-q) (by omega)
        have left := law (n-q+p) (by omega)
        rw [show n-q+q = n by omega] at right
        rw [show n-q+p+q = n+p by omega] at left
        exact left.trans ((ih (n-q) (by omega) (by omega)).trans right.symm)

theorem bounded_period_test {S : List Nat} {m M : Nat}
    (hm : m ∈ S) (pos : 0 < m) (moves : ∀ s ∈ S, 0 < s ∧ s ≤ M)
    (f g u v : Bool) (p : Nat) :
    let w := discrepancy S f g u v
    let B := windowBound m M
    (∃ a, Repeats w a p) ↔ ∀ j < B, w (B+j+p) = w (B+j) := by
  dsimp only
  obtain ⟨a,d,hd,hb,law⟩ := discrepancy_period hm pos moves
  let B := windowBound m M
  let w := discrepancy S f g u v
  have cycle : Repeats w B (2*d) := fun n hn => law n (by dsimp [B] at hn; omega) f g u v
  have eq := period_test (by omega : 0 < 2*d) cycle p
  constructor
  · rintro ⟨b, h⟩ j _
    have late : Repeats w (B+j) (2*d) := fun n hn => cycle n (by omega)
    have first := (period_test (by omega : 0 < 2*d) late p).mp ⟨b,h⟩ 0 (by omega)
    simpa [B, w] using first
  · intro h
    exact eq.mpr (fun j hj => h j (by omega))

def scale (k : Nat) (p : Pay) : Pay := (k*p.1, k*p.2)

private theorem better_scale (f : Bool) {k : Nat} (hk : 0 < k) (p q : Pay) :
    better f (scale k p) (scale k q) = scale k (better f p q) := by
  simp only [better, scale, gt_iff_lt, Nat.mul_lt_mul_left hk,
    ge_iff_le, Nat.mul_le_mul_left_iff hk]
  split <;> try rfl
  split <;> try rfl
  split <;> split <;> rfl

private theorem pick_scale (f : Bool) {k : Nat} (hk : 0 < k) (l : List Pay) :
    pick f (l.map (scale k)) = scale k (pick f l) := by
  induction l with
  | nil => simp [pick, scale]
  | cons p ps ih =>
    change better f (scale k p) (pick f (ps.map (scale k))) = scale k (better f p (pick f ps))
    rw [ih, better_scale f hk]

theorem dilation (S : List Nat) {k : Nat} (hk : 0 < k) (r : Nat) (hr : r < k)
    (n : Nat) (f g : Bool) :
    evaluate (S.map (k*·)) f g (k*n+r) = scale k (evaluate S f g n) := by
  induction n using Nat.strongRecOn generalizing f g with
  | ind n ih =>
    conv => lhs; rw [evaluate]
    conv => rhs; rw [evaluate]
    rw [← pick_scale f hk, List.map_map, List.map_map]
    apply congrArg (pick f)
    apply List.map_congr_left
    intro s _
    change (if 0 < k*s ∧ k*s ≤ k*n+r then
        takePay (k*s) (evaluate (S.map (k*·)) g f (k*n+r-k*s)) else (0,0)) =
      scale k (if 0 < s ∧ s ≤ n then takePay s (evaluate S g f (n-s)) else (0,0))
    by_cases valid : 0 < s ∧ s ≤ n
    · have fit := Nat.mul_le_mul_left k valid.2
      have hmul : k*n+r-k*s = k*(n-s)+r := by rw [Nat.mul_sub]; omega
      rw [if_pos valid, if_pos ⟨Nat.mul_pos hk valid.1, by omega⟩, hmul,
          ih (n-s) (by obtain ⟨_,_⟩ := valid; omega) g f]
      simp [scale, takePay, Nat.mul_add]
    · have invalid : ¬(0 < k*s ∧ k*s ≤ k*n+r) := by
        intro h
        apply valid
        constructor
        · by_cases e : s=0
          · simp [e] at h
          · omega
        · apply Nat.le_of_not_gt
          intro big
          have up := Nat.mul_le_mul_left k (show n+1 ≤ s by omega)
          rw [Nat.mul_succ] at up
          omega
      simp [valid, invalid, scale]

end PayoffPeriod
