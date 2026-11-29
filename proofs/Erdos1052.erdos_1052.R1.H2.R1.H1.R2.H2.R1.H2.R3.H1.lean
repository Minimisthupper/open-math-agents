import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R3

private lemma sq_mod (p k : ℕ) (h : p % 3 = 1 ∨ p % 3 = 2) : p ^ (2 * k) % 3 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  have : p ^ 2 % 3 = 1 := by
    rcases h with h | h <;> simp [Nat.pow_mod, h]
  rw [this, one_pow]; rfl

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R3.H1 := by
  intro p e
  constructor
  · rintro ⟨h, k, rfl⟩
    have h1 := sq_mod p k (Or.inr h)
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_succ, Nat.add_mod, Nat.mul_mod, h1, h]
  · rintro (h | ⟨h, k, rfl⟩)
    · intro hd
      have : p ^ e % 3 = 1 := by rw [Nat.pow_mod, h, one_pow]; rfl
      omega
    · intro hd
      have h1 := sq_mod p k (Or.inr h)
      rw [← two_mul] at hd
      omega
