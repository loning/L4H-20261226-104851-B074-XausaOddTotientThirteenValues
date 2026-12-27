import Target
import Mathlib

namespace Xausa

def run (i n : ℕ) : ℕ :=
  ((List.range n).drop i).foldr (fun k t => (2*k+1+t).totient) 0

lemma step (i n : ℕ) (h : i < n) :
    run i n = (2*i+1+run (i+1) n).totient := by
  have hd : (List.range n).drop i = i :: (List.range n).drop (i+1) := by
    exact List.drop_eq_getElem_cons (by simpa) |>.trans
      (congrArg (fun x => x :: (List.range n).drop (i+1)) (List.getElem_range (by simpa)))
  unfold run
  rw [hd, List.foldr_cons]

theorem inner_even (i n : ℕ) (hi : 1 ≤ i) (hin : i < n) : Even (run i n) := by
  rw [step i n hin]
  exact Nat.totient_even (by omega)

theorem inner_positive (i n : ℕ) (hin : i < n) : 0 < run i n := by
  rw [step i n hin]
  exact Nat.totient_pos.mpr (by omega)

theorem output_parity (n : ℕ) (hn : 2 ≤ n) : Even (xausaOdd n) := by
  change Even (run 0 n)
  rw [step 0 n (by omega)]
  change Even ((1 + run 1 n).totient)
  have he := inner_even 1 n (by omega) (by omega)
  have hp := inner_positive 1 n (by omega)
  obtain ⟨k, hk⟩ := he
  exact Nat.totient_even (by omega)

def fasterPhi (n : ℕ) : ℕ :=
  if _h : 1 < n then
    let p := n.minFac
    let m := n / p
    (if m % p = 0 then p else p - 1) * fasterPhi m
  else n
termination_by n
decreasing_by
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have := hp.two_le
  exact Nat.div_lt_self (by omega) (by omega)

theorem fasterPhi_eq (n : ℕ) : fasterPhi n = n.totient := by
  rw [fasterPhi]
  split_ifs with hn
  · let p := n.minFac
    let m := n / p
    change (if m % p = 0 then p else p - 1) * fasterPhi m = _
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ n := Nat.minFac_dvd n
    have hm : m < n := Nat.div_lt_self (by omega) hp.one_lt
    have he : p * m = n := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel hd)
    rw [fasterPhi_eq m]
    conv_rhs => rw [← he]
    split_ifs with h
    · exact (Nat.totient_mul_of_prime_of_dvd hp (Nat.dvd_of_mod_eq_zero h)).symm
    · exact (Nat.totient_mul_of_prime_of_not_dvd hp (fun hd => h (Nat.mod_eq_zero_of_dvd hd))).symm
  · interval_cases n <;> simp
termination_by n

def fastOdd (n : ℕ) : ℕ :=
  (List.range n).foldr (fun i t => fasterPhi (2*i+1+t)) 0

theorem fastOdd_eq (n : ℕ) : fastOdd n = xausaOdd n := by
  simp only [fastOdd, xausaOdd, fasterPhi_eq]

theorem list_seen :
    ∀ v ∈ ([1, 2, 6, 12, 18, 20, 22, 36, 42, 48, 72, 96, 108] : List ℕ),
      ∃ n, 1 ≤ n ∧ n ≤ 49 ∧ xausaOdd n = v := by
  have h : ∀ v ∈ ([1, 2, 6, 12, 18, 20, 22, 36, 42, 48, 72, 96, 108] : List ℕ),
      v ∈ (List.range 49).map (fun n => fastOdd (n+1)) := by decide +kernel
  intro v hv
  obtain ⟨n, hn, hval⟩ := List.mem_map.mp (h v hv)
  exact ⟨n+1, by omega, by have := List.mem_range.mp hn; omega,
    (fastOdd_eq _).symm.trans hval⟩

theorem baseChunk (lo size : ℕ)
    (checked : ((List.range size).all (fun k =>
      ([1, 2, 6, 12, 18, 20, 22, 36, 42, 48, 72, 96, 108] : List ℕ).contains
        (fastOdd (lo+1+k)))) = true) :
    ∀ n, lo+1 ≤ n → n ≤ lo+size →
      xausaOdd n ∈ ([1, 2, 6, 12, 18, 20, 22, 36, 42, 48, 72, 96, 108] : List ℕ) := by
  intro n hlo hhi
  have hk : n-(lo+1) < size := by omega
  have hb := List.all_eq_true.mp checked (n-(lo+1)) (List.mem_range.mpr hk)
  have he : lo+1+(n-(lo+1)) = n := by omega
  simpa only [he, fastOdd_eq, List.contains_iff_mem] using hb

#print axioms output_parity
#print axioms fasterPhi_eq
#print axioms list_seen

end Xausa
