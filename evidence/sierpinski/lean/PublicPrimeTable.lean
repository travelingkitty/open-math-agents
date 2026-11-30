import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.Linarith
import ResidueCoverage

namespace ProthFold
-- Proth criterion from @desenyon’s parent reduction.
private theorem proth_of_dvd {k a m : ℕ} (hk : 0 < k) (hsize : k < 2 ^ (m + 1))
    (hd : k * 2 ^ (m + 1) + 1 ∣ a ^ (2 ^ m) + 1) :
    (k * 2 ^ (m + 1) + 1).Prime := by
  let N := k * 2 ^ (m + 1) + 1
  have hpos : 1 < N := by simpa [N] using Nat.mul_pos hk (Nat.two_pow_pos (m + 1))
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdiv : p ∣ N := Nat.minFac_dvd _
  have hp2 : p ≠ 2 := by
    intro heq
    rw [heq] at hdiv
    dsimp [N] at hdiv
    rw [pow_succ, ← Nat.mul_assoc] at hdiv
    omega
  obtain ⟨t, ht⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 (hdiv.trans hd)
  have ht0 : 0 < t := by
    by_contra! hz
    have := hp.one_lt
    simp [show t = 0 by omega] at ht
    omega
  have hle : 2 ^ (m + 1) < p := by nlinarith [Nat.le_mul_of_pos_left (2 ^ (m + 1)) ht0]
  by_contra hn
  have hs : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega : 0 < N) hn
  dsimp [N] at hs
  nlinarith [Nat.mul_le_mul (by omega : k ≤ p - 1) (by omega : 2 ^ (m + 1) ≤ p - 1),
    Nat.sub_add_cancel (by omega : 1 ≤ p)]

private theorem proth_residue {k a m : ℕ} (hk : 0 < k) (hsize : k < 2 ^ (m + 1))
    (h : (fun x : ℕ => x ^ 2 % (k * 2 ^ (m + 1) + 1))^[m] (a ^ k % (k * 2 ^ (m + 1) + 1)) =
      k * 2 ^ (m + 1)) : (k * 2 ^ (m + 1) + 1).Prime := by
  let N := k * 2 ^ (m + 1) + 1
  have lift (i : ℕ) : (fun x : ℕ => x ^ 2 % N)^[i] (a ^ k % N) ≡
      (a ^ k) ^ (2 ^ i) [MOD N] := by
    induction i with
    | zero => simpa using Nat.mod_modEq (a ^ k) N
    | succ i ih =>
      rw [Function.iterate_succ_apply', pow_succ 2 i, pow_mul]
      exact (Nat.mod_modEq _ _).trans (ih.pow 2)
  apply proth_of_dvd (a := a ^ k) hk hsize
  apply Nat.modEq_zero_iff_dvd.mp
  have he := (lift m).symm.add_right 1
  change (fun x : ℕ => x ^ 2 % N)^[m] (a ^ k % N) = _ at h
  rw [h] at he
  exact he.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl N))

private theorem natIter (f : Nat → Nat) (m x : Nat) :
    iterate f m x = f^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate, Function.iterate_succ_apply', ih]

theorem prime_of_valid {k n : Nat} (h : Valid (k,n)) : (k*2^n+1).Prime := by
  obtain ⟨hk,hn,hs,hr⟩ := h
  cases n with
  | zero => omega
  | succ m =>
    apply proth_residue (a := 3) hk hs
    have e := (replay_eq k (m+1)).symm.trans hr
    simpa only [Nat.add_sub_cancel, Nat.shiftLeft_eq, natIter] using e

theorem allVerifiedPrimes : ∀ r ∈ allRows, (r.1*2^r.2+1).Prime := by
  intro r hr
  exact prime_of_valid (allVerifiedResidues r hr)

theorem all156_of_remaining (tail : ∀ k ∈ remaining, ∃ n : Nat, (k*2^n+1).Prime) :
    ∀ k ∈ all156, ∃ n : Nat, (k*2^n+1).Prime :=
  complete_from_tail (fun k n => (k*2^n+1).Prime) (fun _ h => prime_of_valid h) tail

end ProthFold
#print axioms ProthFold.allVerifiedPrimes
#print axioms ProthFold.all156_of_remaining
