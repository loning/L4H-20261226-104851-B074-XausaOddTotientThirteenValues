import PrimeResidues

namespace Xausa

theorem prime_run_avoids_quadratic_image (n lo hi q : ℕ)
    (hq : 1 < q) (hwidth : lo + q ≤ hi) (hb : hi ≤ n)
    (hlo : 1 ≤ lo) (large : q < 2 * lo + 1)
    (primes : ∀ i, lo ≤ i → i < hi → (2*i+1+run (i+1) n).Prime)
    (r : ℕ) :
    (run hi n + hi*(hi-1) + 1) % q ≠ ((r+1)*r) % q := by
  let d := (q + r%q - (lo-1)%q) % q
  have qpos : 0 < q := by omega
  have hd : d < q := Nat.mod_lt _ qpos
  have he :
      (lo - 1 + d) % q = r % q := by
    let shift := q + r % q - (lo - 1) % q
    change (lo - 1 + shift % q) % q = r % q
    have hr := Nat.mod_lt r qpos
    have hl := Nat.mod_lt (lo-1) qpos
    have eq : (lo - 1) % q + shift = q + r % q := by dsimp [shift]; omega
    calc
      _ = (lo - 1 + shift) % q := Nat.add_mod_mod _ _ _
      _ = ((lo - 1) % q + shift) % q := (Nat.mod_add_mod _ _ _).symm
      _ = r % q := by rw [eq, Nat.add_mod_left, Nat.mod_mod]
  let i := lo+d
  have hi₁ : lo ≤ i := by dsimp [i]; omega
  have hi₂ : i < hi := by dsimp [i]; omega
  have eqi : i - 1 = lo - 1 + d := by dsimp [i]; omega
  have hr₁ : i - 1 ≡ r [MOD q] := by rw [Nat.ModEq, eqi]; exact he
  have hr₂ : i ≡ r + 1 [MOD q] := by
    simpa only [Nat.sub_add_cancel (hlo.trans hi₁)] using hr₁.add_right 1
  have product : (i * (i-1)) % q = ((r+1)*r) % q := hr₂.mul hr₁
  let a := 2*i+1+run (i+1) n
  have harg := argument_in_prime_run n lo hi i hb hi₁ hi₂ primes
  change a + i * (i - 1) = _ at harg
  intro hc
  rw [← harg, ← product] at hc
  have divided : q ∣ a := (Nat.right_modEq_add_iff).1 (by simpa [Nat.ModEq, add_comm] using hc.symm)
  have hp : a.Prime := primes i hi₁ hi₂
  rcases (Nat.dvd_prime hp).1 divided with e | e
  · omega
  · dsimp [a] at e
    omega

theorem prime_run_residues_seven (n lo hi : ℕ) (hwidth : lo+7 ≤ hi) (hb : hi ≤ n) (hl : 4 ≤ lo)
    (primes : ∀ i, lo ≤ i → i < hi → (2*i+1+run (i+1) n).Prime) :
    let c := run hi n+hi*(hi-1)
    c % 105 = 3 ∨ c % 105 = 42 ∨ c % 105 = 63 ∨
      c % 105 = 72 ∨ c % 105 = 87 ∨ c % 105 = 93 := by
  let c := run hi n+hi*(hi-1)
  have h3 : c%3 = 0 := long_run_mod3 n lo hi (by omega) hb (by omega) primes
  have h5 : c%5 = 2 ∨ c%5 = 3 := wider_run_forces_mod5 n lo hi (by omega) hb (by omega) primes
  have avoid := prime_run_avoids_quadratic_image n lo hi 7 (by decide) hwidth hb (by omega) (by omega) primes
  have h0 := avoid 0
  have h1 := avoid 1
  have h2 := avoid 2
  have h3' := avoid 3
  change c % 105 = 3 ∨ c % 105 = 42 ∨ c % 105 = 63 ∨
    c % 105 = 72 ∨ c % 105 = 87 ∨ c % 105 = 93
  change (c+1)%7 ≠ 0 at h0
  change (c+1)%7 ≠ 2 at h1
  change (c+1)%7 ≠ 6 at h2
  change (c+1)%7 ≠ 5 at h3'
  have h7 : c%7 = 0 ∨ c%7 = 2 ∨ c%7 = 3 := by
    have hc : (c+1)%7 = (c%7+1)%7 := (Nat.mod_add_mod _ _ _).symm
    rw [hc] at h0 h1 h2 h3'
    have bound := Nat.mod_lt c (by decide : 0 < 7)
    interval_cases h : c % 7 <;> simp_all
  have table : ∀ r : Fin 105, r.val % 3 = 0 →
      (r.val % 5 = 2 ∨ r.val % 5 = 3) →
      (r.val % 7 = 0 ∨ r.val % 7 = 2 ∨ r.val % 7 = 3) →
      r.val = 3 ∨ r.val = 42 ∨ r.val = 63 ∨ r.val = 72 ∨ r.val = 87 ∨ r.val = 93 := by
    decide +kernel
  let r : Fin 105 := ⟨c%105, Nat.mod_lt _ (by decide)⟩
  simpa only [r] using table r (by dsimp [r]; omega) (by dsimp [r]; omega)
    (by dsimp [r]; omega)

end Xausa

#print axioms Xausa.prime_run_avoids_quadratic_image
#print axioms Xausa.prime_run_residues_seven
