module
public import Mathlib.NumberTheory.Fermat

@[expose] public section
namespace SierpinskiFourSieve

/-! Read the lineup before paddling out. A small divisor can rule out a whole
progression of exponents, since powers of two repeat modulo that divisor. -/

structure Rule where
  period : Nat
  residue : Nat
  divisor : Nat
deriving DecidableEq, Repr

abbrev Valid (k L : Nat) (s : Rule) : Prop :=
  1 < s.divisor ∧ s.divisor < k+1 ∧ s.period ∣ L ∧
  2^s.period % s.divisor = 1 % s.divisor ∧ (k*2^s.residue+1) % s.divisor = 0

def allowed (L : Nat) (rs : List Rule) : List Nat :=
  (List.range L).filter (fun a => rs.all (fun s => a % s.period != s.residue))

private theorem avoids {k L n : Nat} {s : Rule} (hs : Valid k L s)
    (hp : (k*2^n+1).Prime) : n % L % s.period ≠ s.residue := by
  intro he
  obtain ⟨hgt, hlt, hd, cycle, bad⟩ := hs
  rw [Nat.mod_mod_of_dvd n hd] at he
  have cyc : (2 : Nat)^s.period ≡ 1 [MOD s.divisor] := cycle
  have eqpow : (2 : Nat)^n ≡ 2^s.residue [MOD s.divisor] := by
    conv_lhs => rw [← Nat.div_add_mod n s.period, pow_add, pow_mul]
    simpa only [one_pow, one_mul, he] using (cyc.pow (n/s.period)).mul_right (2^(n%s.period))
  have same : (k*2^n+1) % s.divisor = (k*2^s.residue+1) % s.divisor :=
    (eqpow.mul_left k).add_right 1
  have dv := Nat.dvd_of_mod_eq_zero (same.trans bad)
  have lower : k ≤ k * 2^n := Nat.le_mul_of_pos_right k (Nat.two_pow_pos n)
  rcases (Nat.dvd_prime hp).mp dv with h | h <;> omega

theorem prime_mem_allowed {k L n : Nat} {rs : List Rule} (hl : 0 < L)
    (valid : rs.all (fun s => decide (Valid k L s)) = true)
    (hp : (k*2^n+1).Prime) : n % L ∈ allowed L rs := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Nat.mod_lt n hl), List.all_eq_true.mpr ?_⟩
  intro s hs
  have h := avoids (of_decide_eq_true (List.all_eq_true.mp valid s hs)) hp
  simpa using h

def four : List Nat := [21181, 24737, 55459, 67607]

def rules : Nat → Nat → List Rule
  | 72, 21181 => [⟨2,1,3⟩, ⟨3,0,7⟩, ⟨4,2,5⟩, ⟨8,0,17⟩, ⟨12,4,13⟩]
  | 72, 24737 => [⟨2,0,3⟩, ⟨3,0,7⟩, ⟨4,1,5⟩, ⟨8,3,17⟩, ⟨12,11,13⟩]
  | 72, 55459 => [⟨2,1,3⟩, ⟨3,2,7⟩, ⟨4,0,5⟩, ⟨12,6,13⟩, ⟨36,34,37⟩]
  | 72, 67607 => [⟨2,0,3⟩, ⟨4,1,5⟩, ⟨8,7,17⟩, ⟨9,3,73⟩, ⟨12,7,13⟩, ⟨18,11,19⟩, ⟨36,15,37⟩]
  | 360, 21181 => [⟨2,1,3⟩, ⟨3,0,7⟩, ⟨4,2,5⟩, ⟨8,0,17⟩, ⟨10,6,11⟩, ⟨12,4,13⟩]
  | 360, 24737 => [⟨2,0,3⟩, ⟨3,0,7⟩, ⟨4,1,5⟩, ⟨5,0,31⟩, ⟨8,3,17⟩, ⟨10,9,11⟩, ⟨12,11,13⟩]
  | 360, 55459 => [⟨2,1,3⟩, ⟨3,2,7⟩, ⟨4,0,5⟩, ⟨10,2,11⟩, ⟨12,6,13⟩, ⟨36,34,37⟩, ⟨180,10,181⟩]
  | 360, 67607 => [⟨2,0,3⟩, ⟨4,1,5⟩, ⟨5,3,31⟩, ⟨8,7,17⟩, ⟨9,3,73⟩, ⟨10,5,11⟩, ⟨12,7,13⟩, ⟨18,11,19⟩, ⟨20,19,41⟩, ⟨30,17,331⟩, ⟨36,15,37⟩]
  | 27720, 21181 => [⟨2,1,3⟩, ⟨3,0,7⟩, ⟨4,2,5⟩, ⟨8,0,17⟩, ⟨10,6,11⟩, ⟨11,0,89⟩, ⟨11,10,23⟩, ⟨12,4,13⟩, ⟨22,8,683⟩, ⟨35,15,71⟩]
  | 27720, 24737 => [⟨2,0,3⟩, ⟨3,0,7⟩, ⟨4,1,5⟩, ⟨5,0,31⟩, ⟨8,3,17⟩, ⟨10,9,11⟩, ⟨12,11,13⟩]
  | 27720, 55459 => [⟨2,1,3⟩, ⟨3,2,7⟩, ⟨4,0,5⟩, ⟨10,2,11⟩, ⟨12,6,13⟩, ⟨14,2,43⟩, ⟨36,34,37⟩, ⟨180,10,181⟩, ⟨210,10,211⟩, ⟨1848,922,3697⟩]
  | 27720, 67607 => [⟨2,0,3⟩, ⟨4,1,5⟩, ⟨5,3,31⟩, ⟨8,7,17⟩, ⟨9,3,73⟩, ⟨10,5,11⟩, ⟨11,4,23⟩, ⟨12,7,13⟩, ⟨14,9,43⟩, ⟨18,11,19⟩, ⟨20,19,41⟩, ⟨28,11,29⟩, ⟨30,17,331⟩, ⟨36,15,37⟩]
  | _, _ => []

def periods : List Nat := [72, 360, 27720]

private theorem allValid :
    periods.all (fun L => four.all (fun k => (rules L k).all (fun s => decide (Valid k L s)))) = true := by
  decide +kernel

theorem necessary {k L n : Nat} (hk : k ∈ four) (hl : L ∈ periods) (hp : (k*2^n+1).Prime) :
    n % L ∈ allowed L (rules L k) := by
  have positive : periods.all (fun d => decide (0 < d)) = true := by decide +kernel
  exact prime_mem_allowed (of_decide_eq_true (List.all_eq_true.mp positive L hl))
    (List.all_eq_true.mp (List.all_eq_true.mp allValid L hl) k hk) hp

theorem witness_iff {k L : Nat} (hk : k ∈ four) (hl : L ∈ periods) :
    (∃ n : Nat, (k*2^n+1).Prime) ↔
      ∃ a ∈ allowed L (rules L k), ∃ q : Nat, (k*2^(L*q+a)+1).Prime := by
  constructor
  · rintro ⟨n, hp⟩
    exact ⟨n%L, necessary hk hl hp, n/L, by rwa [Nat.div_add_mod]⟩
  · rintro ⟨a, _, q, hp⟩
    exact ⟨_, hp⟩

theorem classes360_21181 : allowed 360 (rules 360 21181) = [20, 44, 68, 92, 140, 164, 188, 212, 260, 284, 308, 332] := by decide +kernel

theorem classes360_24737 : allowed 360 (rules 360 24737) = [7, 31, 103, 127, 151, 223, 247, 271, 343] := by decide +kernel

theorem classes360_55459 : allowed 360 (rules 360 55459) = [46, 58, 94, 118, 130, 154, 166, 226, 238, 274, 298, 310, 334, 346] := by decide +kernel

theorem classes360_67607 : allowed 360 (rules 360 67607) = [27, 131, 171, 251] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem count27720_21181 : (allowed 27720 (rules 27720 21181)).length = 648 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem count27720_24737 : (allowed 27720 (rules 27720 24737)).length = 693 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem count27720_55459 : (allowed 27720 (rules 27720 55459)).length = 895 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem count27720_67607 : (allowed 27720 (rules 27720 67607)).length = 200 := by decide +kernel

def original72 (k : Nat) : List Nat :=
  (List.range 72).filter fun a => (k*2^a+1).Coprime (2^72-1)

private theorem data72 : four.all (fun k =>
    decide (allowed 72 (rules 72 k) = original72 k)) = true := by decide +kernel

private theorem nestedRules : four.all (fun k =>
    (rules 72 k).all (fun s => decide (s ∈ rules 27720 k))) = true := by decide +kernel

theorem refines_original {k a : Nat} (hk : k ∈ four) (ha : a ∈ allowed 27720 (rules 27720 k)) :
    a % 72 ∈ original72 k := by
  rw [← of_decide_eq_true (List.all_eq_true.mp data72 k hk)]
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)), List.all_eq_true.mpr ?_⟩
  intro s hs
  have big : s ∈ rules 27720 k := by
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp nestedRules k hk) s hs)
  have good : Valid k 72 s := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp allValid 72 (by decide)) k hk) s hs)
  rw [Nat.mod_mod_of_dvd a good.2.2.1]
  exact List.all_eq_true.mp (List.mem_filter.mp ha).2 s big

theorem baseline_lifts : 385 * ((four.map fun k => (original72 k).length).sum) = 5005 := by decide +kernel

theorem remaining_classes :
    (four.map fun k => (allowed 27720 (rules 27720 k)).length).sum = 2436 := by
  simp [four, count27720_21181, count27720_24737, count27720_55459, count27720_67607]

theorem excluded {k L n : Nat} (hk : k ∈ four) (hl : L ∈ periods)
    (outside : n % L ∉ allowed L (rules L k)) : ¬(k*2^n+1).Prime :=
  fun prime => outside (necessary hk hl prime)

end SierpinskiFourSieve
#print axioms SierpinskiFourSieve.witness_iff
#print axioms SierpinskiFourSieve.classes360_67607
#print axioms SierpinskiFourSieve.count27720_67607
#print axioms SierpinskiFourSieve.refines_original
#print axioms SierpinskiFourSieve.remaining_classes
