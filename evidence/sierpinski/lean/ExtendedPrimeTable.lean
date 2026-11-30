import PublicPrimeTable
import Checkpoint60443
import Checkpoint46471
import Checkpoint46187
import Checkpoint25819
import Checkpoint7013
import Checkpoint27923
import Checkpoint74269
import Checkpoint48833
import Checkpoint39781
import Checkpoint60541
import Checkpoint59569
import Checkpoint34999

namespace ProthFold.Extension

def newRows : List (Nat × Nat) := [(60443, 95901), (46471, 96640), (46187, 104907), (25819, 111842), (7013, 126113), (27923, 158625), (74269, 167546), (48833, 167897), (39781, 176088), (60541, 176340), (59569, 390454), (34999, 462058)]
def rows : List (Nat × Nat) := ProthFold.allRows ++ newRows
def remaining : List Nat := [4847, 5359, 10223, 19249, 27653, 28433, 33661, 44131, 46157, 54767, 65567, 69109]

private theorem addRow {p : Nat × Nat} {ps : List (Nat × Nat)} (hp : Valid p)
    (hs : ∀ r ∈ ps, Valid r) : ∀ r ∈ p :: ps, Valid r := by
  intro r hr
  rcases List.mem_cons.mp hr with he | ht
  · exact he ▸ hp
  · exact hs r ht

private theorem validNew : ∀ r ∈ newRows, Valid r := (addRow ProthCheckpoint.K60443.valid (addRow ProthCheckpoint.K46471.valid (addRow ProthCheckpoint.K46187.valid (addRow ProthCheckpoint.K25819.valid (addRow ProthCheckpoint.K7013.valid (addRow ProthCheckpoint.K27923.valid (addRow ProthCheckpoint.K74269.valid (addRow ProthCheckpoint.K48833.valid (addRow ProthCheckpoint.K39781.valid (addRow ProthCheckpoint.K60541.valid (addRow ProthCheckpoint.K59569.valid (addRow ProthCheckpoint.K34999.valid (fun _ h => by simp at h)))))))))))))

theorem allPrimes : ∀ r ∈ rows, (r.1*2^r.2+1).Prime := by
  intro r hr
  rcases List.mem_append.mp hr with ho | hn
  · exact ProthFold.allVerifiedPrimes r ho
  · exact ProthFold.prime_of_valid (validNew r hn)

theorem rowCount : rows.length = 144 := by decide +kernel
theorem remainingCount : remaining.length = 12 := by decide +kernel
theorem coefficientsDistinct : (rows.map Prod.fst).Nodup := by decide +kernel
theorem allWitnessesListed : rows.all (fun r => ProthFold.all156.contains r.1) = true := by decide +kernel
theorem exactRemainder :
    ProthFold.all156.filter (fun k => !(rows.map Prod.fst).contains k) = remaining := by decide +kernel

private theorem splitOld : (ProthFold.remaining.all (fun k =>
    (newRows.map Prod.fst).contains k || remaining.contains k)) = true := by decide +kernel

theorem all156_of_remaining (tail : ∀ k ∈ remaining, ∃ n : Nat, (k*2^n+1).Prime) :
    ∀ k ∈ ProthFold.all156, ∃ n : Nat, (k*2^n+1).Prime := by
  apply ProthFold.all156_of_remaining
  intro k hk
  have h := List.all_eq_true.mp splitOld k hk
  rcases Bool.or_eq_true_iff.mp h with ha | hb
  · have mem : k ∈ newRows.map Prod.fst := by simpa using ha
    obtain ⟨row, member, eqn⟩ := List.mem_map.mp mem
    subst k
    exact ⟨row.2, ProthFold.prime_of_valid (validNew row member)⟩
  · exact tail k (by simpa using hb)

end ProthFold.Extension
#print axioms ProthFold.Extension.allPrimes
#print axioms ProthFold.Extension.all156_of_remaining
