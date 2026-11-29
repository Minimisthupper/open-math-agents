import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R3
-- H2 := ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3

private lemma aux_dvd (p k : ℕ) (hp : p % 3 = 2) (hk : Odd k) : 3 ∣ 1 + p ^ k := by
  obtain ⟨m, rfl⟩ := hk
  have h4 : (p ^ 2) % 3 = 1 := by
    rw [Nat.pow_mod, hp]
  have h5 : (p ^ (2 * m)) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod, h4]; simp
  have h6 : (p ^ (2 * m + 1)) % 3 = 2 := by
    rw [pow_succ, Nat.mul_mod, h5, hp]
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R3.H2 := by
  intro P e
  rw [Nat.factorization_prod (fun x _ => by positivity)]
  rw [Finset.card_filter, Finset.sum_apply']
  apply Finset.sum_le_sum
  intro p _
  split_ifs with h
  · exact Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by positivity) (aux_dvd p (e p) h.1 h.2)
  · exact Nat.zero_le _
