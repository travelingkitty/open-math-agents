import ProthReplayCorrect
import ProthEvidenceShort

namespace ProthCheckpoint

-- Read the lineup first: once the current residue is known, the next stretch
-- of squarings can be verified on its own and joined to the preceding stretch.
def run (k n steps x : Nat) : Nat :=
  ProthReplay.repeated k n (2^n-1) (k*2^n+1) steps x

theorem appendSteps {k n i j x y z : Nat} (left : run k n i x = y)
    (right : run k n j y = z) : run k n (i+j) x = z := by
  have join (a b v : Nat) : run k n (a+b) v = run k n b (run k n a v) := by
    induction a generalizing v with
    | zero => rw [Nat.zero_add]; rfl
    | succ a ih =>
      rw [Nat.succ_add]
      exact ih _
  rw [join,left,right]

private theorem iterate_pow (N m x : Nat) :
    ProthFold.iterate (fun y => y^2 % N) m (x%N) = (x^(2^m)) % N := by
  induction m with
  | zero => simp [ProthFold.iterate]
  | succ m ih => rw [ProthFold.iterate, ih, ← Nat.pow_mod, ← Nat.pow_mul, Nat.pow_succ]

theorem valid_of_run {k n : Nat} (hk : 0 < k) (hn : 0 < n) (hs : k < 2^n)
    (h : run k n (n-1) (3^k % (k*2^n+1)) = k <<< n) : ProthFold.Valid (k,n) := by
  refine ⟨hk,hn,hs,?_⟩
  rw [ProthFold.replay_eq,iterate_pow]
  exact (ProthReplay.repeated_correct hk n (n-1) (3^k)).symm.trans h

end ProthCheckpoint
#print axioms ProthCheckpoint.valid_of_run
