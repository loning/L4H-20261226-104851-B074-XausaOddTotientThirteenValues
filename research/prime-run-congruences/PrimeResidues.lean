import PrimeRuns

namespace Xausa

theorem argument_in_prime_run (n lo hi i : ℕ) (hb : hi ≤ n) (hi₁ : lo ≤ i) (hi₂ : i < hi)
    (primes : ∀ k, lo ≤ k → k < hi → (2*k+1+run (k+1) n).Prime) :
    (2*i+1+run (i+1) n)+i*(i-1) = run hi n+hi*(hi-1)+1 := by
  have hstep := invariant_prime_run n (i+1) hi (by omega) hb
    (fun k hk hh => primes k (by omega) hh)
  cases i with
  | zero => simp_all; omega
  | succ i =>
    simp only [Nat.add_sub_cancel_right] at *
    nlinarith only [hstep]

theorem long_run_mod3 (n lo hi : ℕ) (hwidth : lo+3 ≤ hi) (hb : hi ≤ n) (hl : 2 ≤ lo)
    (primes : ∀ k, lo ≤ k → k < hi → (2*k+1+run (k+1) n).Prime) :
    (run hi n+hi*(hi-1)) % 3 = 0 := by
  let c := run hi n+hi*(hi-1)
  have general (i : ℕ) (hl' : lo ≤ i) (hh : i < hi) :
      (c+1)%3 ≠ ((i%3)*((i+2)%3))%3 := by
    have hpos : 1 ≤ i := by omega
    have hshift : (i-1)%3 = (i+2)%3 := by omega
    have hf := congrArg (· % 3) (argument_in_prime_run n lo hi i hb hl' hh primes)
    change (_+_)%3 = (c+1)%3 at hf
    conv_lhs at hf => rw [Nat.add_mod, Nat.mul_mod i (i-1), hshift]
    intro eq
    have harg : (2*i+1+run (i+1) n)%3=0 := by omega
    have hp := primes i hl' hh
    have hdiv := Nat.dvd_of_mod_eq_zero harg
    rcases (Nat.dvd_prime hp).mp hdiv with h | h
    · omega
    · omega
  have h0 := general lo le_rfl (by omega)
  have h1 := general (lo+1) (by omega) (by omega)
  have h2 := general (lo+2) (by omega) (by omega)
  have expand (k : ℕ) : (k % 3) * ((k+2)%3) % 3 = (if k%3=2 then 2 else 0) := by
    have hk : k%3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases h : k%3 <;> (have h' : (k+2)%3 = ((k%3+2)%3) := by omega) <;> simp [h',h]
  rw [expand, Nat.add_zero] at h0
  rw [expand] at h1 h2
  split_ifs at h0 h1 h2 <;> omega

theorem wider_run_forces_mod5 (n lo hi : ℕ) (hwidth : lo+5 ≤ hi) (hb : hi ≤ n) (hl : 3 ≤ lo)
    (primes : ∀ k, lo ≤ k → k < hi → (2*k+1+run (k+1) n).Prime) :
    (run hi n+hi*(hi-1)) % 5 = 2 ∨ (run hi n+hi*(hi-1)) % 5 = 3 := by
  let c := run hi n+hi*(hi-1)
  have general (i : ℕ) (hlx : lo ≤ i) (hh : i < hi) :
      (c+1)%5 ≠ ((i%5)*((i+4)%5))%5 := by
    have hpos : 1 ≤ i := by omega
    have hshift : (i-1)%5 = (i+4)%5 := by omega
    have hf := congrArg (· % 5) (argument_in_prime_run n lo hi i hb hlx hh primes)
    change (_+_)%5 = (c+1)%5 at hf
    conv_lhs at hf => rw [Nat.add_mod, Nat.mul_mod i (i-1), hshift]
    intro eq
    have harg : (2*i+1+run (i+1) n)%5=0 := by omega
    have hp := primes i hlx hh
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero harg) with h | h <;> omega
  have sample (r : ℕ) (hr : r < 5) : (c+1)%5 ≠ r*((r+4)%5)%5 := by
    let d := (5+r-lo%5)%5
    have hd : d < 5 := Nat.mod_lt _ (by decide)
    have hx : (lo+d)%5=r := by dsimp [d]; omega
    have hy : (lo+d+4)%5=(r+4)%5 := by omega
    simpa only [hx,hy] using general (lo+d) (by omega) (by omega)
  have h0 := sample 0 (by decide)
  have h2 := sample 2 (by decide)
  have h3 := sample 3 (by decide)
  change c%5 = 2 ∨ c%5 = 3
  norm_num at h0 h2 h3
  have hc : (c+1)%5 = (c%5+1)%5 := by omega
  omega

theorem prime_run_residues (n lo hi : ℕ) (hwidth : lo+5 ≤ hi) (hb : hi ≤ n) (hl : 3 ≤ lo)
    (primes : ∀ k, lo ≤ k → k < hi → (2*k+1+run (k+1) n).Prime) :
    let c := run hi n+hi*(hi-1)
    c % 15 = 0 ∨ c % 15 = 3 ∨ c % 15 = 12 := by
  have h3 := long_run_mod3 n lo hi (by omega) hb (by omega) primes
  have h5 := wider_run_forces_mod5 n lo hi hwidth hb hl primes
  omega

#print axioms prime_run_residues

#print axioms wider_run_forces_mod5

#print axioms argument_in_prime_run
#print axioms long_run_mod3

end Xausa
