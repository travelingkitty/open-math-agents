module
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
namespace PrefixFermat

/-! Take the set one wave at a time. Each repeated square is reduced modulo
the candidate, and Fermat's little theorem certifies compositeness when the
final residue differs from one. -/

def squareMod (k n mask N x : Nat) : Nat :=
  let z := x*x
  let hi := z >>> n
  let q := hi / k
  let top := (z &&& mask) + ((hi % k) <<< n)
  if q ≤ top then top-q else N-(q-top)

def repeated (k n mask N : Nat) : Nat → Nat → Nat
  | 0, x => x
  | m+1, x => repeated k n mask N m (squareMod k n mask N x)

private theorem undo_shift (z q t N : Nat) (hq : q < N) (ht : t < N)
    (h : (z+q)%N = t%N) : (if q ≤ t then t-q else N-(q-t)) = z%N := by
  have unshift : (t+(N-q))%N = z%N := by
    calc
      _ = (t%N+(N-q))%N := (Nat.mod_add_mod _ _ _).symm
      _ = ((z+q)%N+(N-q))%N := by rw [h]
      _ = (z+q+(N-q))%N := Nat.mod_add_mod _ _ _
      _ = (z+N)%N := by congr 1; omega
      _ = z%N := Nat.add_mod_right _ _
  rw [← unshift]
  split
  · rename_i le
    rw [show t+(N-q) = (t-q)+N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rename_i lt
    rw [show t+(N-q) = N-(q-t) by omega, Nat.mod_eq_of_lt (by omega)]

theorem squareMod_correct {k n x : Nat} (hk : 0 < k) (hx : x < k*2^n+1) :
    squareMod k n (2^n-1) (k*2^n+1) x = (x*x)%(k*2^n+1) := by
  let B := 2^n
  let z := x*x
  let hi := z/B
  let q := hi/k
  let t := z%B+(hi%k)*B
  let N := k*B+1
  have hB : 0 < B := Nat.two_pow_pos n
  have xle : x ≤ k*B := Nat.lt_succ_iff.mp hx
  have qle : q ≤ k*B := by
    dsimp only [q,hi]
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm B k]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul xle xle)
  have rle : (hi%k+1)*B ≤ k*B := Nat.mul_le_mul_right B (Nat.mod_lt _ hk)
  rw [Nat.add_mul, Nat.one_mul] at rle
  have hlo := Nat.mod_lt z hB
  have tlt : t < N := by dsimp only [t,N]; omega
  have identity : z+q = t+q*N := by
    calc
      z+q = (z%B+B*hi)+q := by rw [Nat.mod_add_div]
      _ = (z%B+B*(hi%k+k*q))+q := by rw [show hi%k+k*q = hi from Nat.mod_add_div hi k]
      _ = _ := by dsimp only [t,N]; simp only [Nat.mul_add,Nat.mul_one]; ac_rfl
  unfold squareMod
  simp only [Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq]
  apply undo_shift z q t N (Nat.lt_succ_of_le qle) tlt
  rw [identity, Nat.add_mul_mod_self_right]

theorem repeated_correct {k : Nat} (hk : 0 < k) (n m x : Nat) :
    repeated k n (2^n-1) (k*2^n+1) m (x%(k*2^n+1)) = x^(2^m)%(k*2^n+1) := by
  induction m generalizing x with
  | zero => simp [repeated]
  | succ m ih =>
    rw [repeated, squareMod_correct hk (Nat.mod_lt _ (Nat.zero_lt_succ _)), ← Nat.mul_mod]
    rw [ih, ← Nat.pow_two, ← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm 2 (2^m)]


def lastResidue (a k n : Nat) : Nat :=
  repeated k n (2^n-1) (k*2^n+1) n (a^k % (k*2^n+1))

theorem not_prime {a k n : Nat} (hk : 0 < k) (ha : 0 < a) (hsmall : a < k*2^n+1)
    (failed : lastResidue a k n ≠ 1) : ¬(k*2^n+1).Prime := by
  intro prime
  let N := k*2^n+1
  have coprime : a.Coprime N :=
    (prime.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hsmall) (Nat.le_of_dvd ha h))).symm
  have h : a^N.totient % N = 1 % N := Nat.ModEq.pow_totient coprime
  rw [Nat.totient_prime prime, Nat.mod_eq_of_lt prime.one_lt] at h
  apply failed
  unfold lastResidue
  rw [repeated_correct hk n n, ← Nat.pow_mul]
  simpa only [N, Nat.add_sub_cancel] using h

theorem factor_not_prime {k n d : Nat} (gt : 1 < d) (lt : d < k*2^n+1)
    (hd : (k*2^n+1)%d=0) : ¬(k*2^n+1).Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega

end PrefixFermat
#print axioms PrefixFermat.not_prime
