module
public import SierpinskiFourSieve
public import PrefixFermat
public import SievePrefixQuick
public import PrefixFastFactor21181
public import PrefixFastCover21181
public import PrefixFastFactor24737
public import PrefixFastCover24737
public import PrefixFastFactor55459
public import PrefixFastCover55459
public import PrefixFastFactor67607
public import PrefixFastCover67607

@[expose] public section
namespace SierpinskiFourPrefix
open SierpinskiFourSieve PrefixFastData
set_option maxRecDepth 60000

/-! Read the set one wave at a time. A surviving term either has a certified
proper factor or fails Fermat's test. -/
def divisors (k : Nat) : List (Nat × Nat) :=
  if k == 21181 then f21181 else
  if k == 24737 then f24737 else
  if k == 55459 then f55459 else
  if k == 67607 then f67607 else
  []
def fermat (k : Nat) : List Nat :=
  if k == 21181 then e21181 else
  if k == 24737 then e24737 else
  if k == 55459 then e55459 else
  if k == 67607 then e67607 else
  []
def periodsAndResidues (k : Nat) : List (Nat × Nat) :=
  if k == 21181 then r21181 else
  if k == 24737 then r24737 else
  if k == 55459 then r55459 else
  if k == 67607 then r67607 else
  []

private theorem repeated_eq (k n mask N m x : Nat) :
    SievePrefixKernel.repeated k n mask N m x = PrefixFermat.repeated k n mask N m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => exact ih _

private theorem last_eq (a k n : Nat) :
    SievePrefixKernel.lastResidue a k n = PrefixFermat.lastResidue a k n := by
  unfold SievePrefixKernel.lastResidue PrefixFermat.lastResidue
  apply repeated_eq

private theorem same_exponents {k : Nat} (hk : k ∈ four) :
    SievePrefixFacts.exponents k = fermat k := by
  simp only [four, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with h | h | h | h <;> subst k <;> rfl

private theorem same_rules {k : Nat} (hk : k ∈ four) :
    periodsAndResidues k = (rules 27720 k).map (fun s => (s.period, s.residue)) := by
  simp only [four, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with h | h | h | h <;> subst k <;> rfl

private theorem factorsChecked {k : Nat} (hk : k ∈ four) :
    (divisors k).all (validFactor k) = true := by
  simp only [four, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with h | h | h | h <;> subst k
  · exact f21181Verified
  · exact f24737Verified
  · exact f55459Verified
  · exact f67607Verified

private theorem prefixCovered {k : Nat} (hk : k ∈ four) :
    (List.range 10001).all (accounted (periodsAndResidues k) ((divisors k).map Prod.fst) (fermat k)) = true := by
  simp only [four, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with h | h | h | h <;> subst k
  · exact c21181Verified
  · exact c24737Verified
  · exact c55459Verified
  · exact c67607Verified

theorem all_composite {k n : Nat} (hk : k ∈ four) (hn : n ≤ 10000) :
    1 < k*2^n+1 ∧ ¬(k*2^n+1).Prime := by
  have lower : four.all (fun k => decide (3 < k)) = true := by decide +kernel
  have large : 3 < k := of_decide_eq_true (List.all_eq_true.mp lower k hk)
  have grows := Nat.le_mul_of_pos_right k (Nat.two_pow_pos n)
  refine ⟨by omega, ?_⟩
  intro hp
  have mem := necessary hk (L := 27720) (by decide) hp
  rw [Nat.mod_eq_of_lt (by omega : n < 27720)] at mem
  have okRules : avoids (periodsAndResidues k) n = true := by
    rw [same_rules hk]
    simpa only [avoids, List.all_map, Function.comp_apply, Function.comp_def] using (List.mem_filter.mp mem).2
  have covered := List.all_eq_true.mp (prefixCovered hk) n (List.mem_range.mpr (by omega))
  simp only [accounted, okRules, Bool.not_true, Bool.false_or] at covered
  rcases Bool.or_eq_true_iff.mp covered with factor | test
  · have appears : n ∈ (divisors k).map Prod.fst := by simpa using factor
    obtain ⟨row, hrow, eqn⟩ := List.mem_map.mp appears
    have fact := List.all_eq_true.mp (factorsChecked hk) row hrow
    obtain ⟨gt, lt, hd⟩ := of_decide_eq_true fact
    exact PrefixFermat.factor_not_prime gt lt hd (eqn.symm ▸ hp)
  · have appears : n ∈ fermat k := by simpa using test
    rw [← same_exponents hk] at appears
    have allTrials := List.all_eq_true.mp SievePrefixFacts.evidence k hk
    have trial := List.all_eq_true.mp allTrials n appears
    have failed : PrefixFermat.lastResidue 3 k n ≠ 1 := by simpa only [last_eq, bne_iff_ne] using trial
    exact PrefixFermat.not_prime (by omega) (by decide) (by omega) failed hp

theorem witness_iff_after {k : Nat} (hk : k ∈ four) :
    (∃ n : Nat, (k*2^n+1).Prime) ↔ ∃ a ∈ allowed 27720 (rules 27720 k),
      ∃ q : Nat, 10000 < 27720*q+a ∧ (k*2^(27720*q+a)+1).Prime := by
  constructor
  · intro witness
    obtain ⟨a, ha, q, prime⟩ := (witness_iff hk (L := 27720) (by decide)).mp witness
    refine ⟨a, ha, q, ?_, prime⟩
    by_contra! early
    exact (all_composite hk early).2 prime
  · rintro ⟨a, _, q, _, prime⟩
    exact ⟨_, prime⟩

end SierpinskiFourPrefix
#print axioms SierpinskiFourPrefix.all_composite
#print axioms SierpinskiFourPrefix.witness_iff_after
