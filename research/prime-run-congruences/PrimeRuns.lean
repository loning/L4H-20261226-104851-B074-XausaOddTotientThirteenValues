import Intro

namespace Xausa

theorem odd_argument (i n : ℕ) : Odd (2*i+1+run (i+1) n) := by
  by_cases h : i+1 < n
  · obtain ⟨w, hw⟩ := inner_even (i+1) n (by omega) h
    exact ⟨i+w, by omega⟩
  · have hd : (List.range n).drop (i+1) = [] := List.drop_eq_nil_of_le (by simpa using (show n ≤ i+1 by omega))
    exact ⟨i, by simp [run, hd]⟩

theorem prime_step (i n : ℕ) (hin : i < n)
    (hp : (2*i+1+run (i+1) n).Prime) :
    run i n + i*(i-1) = run (i+1) n + (i+1)*i := by
  rw [step i n hin, Nat.totient_prime hp]
  cases i with
  | zero => simp
  | succ i =>
      simp only [Nat.succ_sub_one]
      have h0 : 2*(i+1)+1+run (i+1+1) n - 1 = 2*(i+1)+run (i+1+1) n := by omega
      change (2*(i+1)+1+run (i+1+1) n-1)+(i+1)*i =
        run (i+1+1) n+(i+1+1)*(i+1)
      rw [h0]
      ring

theorem invariant_prime_run (n lo hi : ℕ) (h : lo ≤ hi) (hb : hi ≤ n)
    (primes : ∀ i, lo ≤ i → i < hi → (2*i+1+run (i+1) n).Prime) :
    run lo n+lo*(lo-1)= run hi n+hi*(hi-1) := by
  induction hi, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
      calc
        _ = run k n+k*(k-1) := ih (by omega) (fun i hl hh => primes i hl (by omega))
        _ = _ := prime_step k n (by omega) (primes k hk (by omega))

theorem prime_run_loss (i n : ℕ) (hin : i < n)
    (hc : ¬ (2*i+1+run (i+1) n).Prime) (hi : 1 ≤ i) :
    run i n + i*(i-1) + 1 ≤ run (i+1) n + (i+1)*i := by
  let a := 2*i+1+run (i+1) n
  have hpos : 0 < a := by unfold a; omega
  have hlt : a.totient < a - 1 := by
    have hupper := Nat.totient_lt a (by unfold a; omega)
    have hne := (Nat.totient_eq_iff_prime hpos).not.mpr hc
    omega
  rw [step i n hin]
  change a.totient + i*(i-1) + 1 ≤ run (i+1) n + (i+1)*i
  have hid : a - 1 + i*(i-1) = run (i+1) n + (i+1)*i := by
    have he : a-1 = 2*i+run (i+1) n := by unfold a; omega
    rw [he]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  omega

#print axioms odd_argument
#print axioms prime_step
#print axioms invariant_prime_run
#print axioms prime_run_loss

end Xausa
