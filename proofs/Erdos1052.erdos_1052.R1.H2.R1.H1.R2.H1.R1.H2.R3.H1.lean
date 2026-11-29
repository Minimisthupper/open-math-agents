import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3.H1
  intro p e
  have key : ∀ k : ℕ, (p ^ (2 * k)) % 3 = (p % 3) ^ (2 * k) % 3 ∧
      (p ^ (2 * k + 1)) % 3 = (p % 3) ^ (2 * k + 1) % 3 := by
    intro k; exact ⟨Nat.pow_mod _ _ _, Nat.pow_mod _ _ _⟩
  have h1 : ∀ k : ℕ, (1 : ℕ) ^ k % 3 = 1 := by intro k; simp
  have h2 : ∀ k : ℕ, (2 : ℕ) ^ (2 * k) % 3 = 1 ∧ (2 : ℕ) ^ (2 * k + 1) % 3 = 2 := by
    intro k
    induction k with
    | zero => decide
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, show 2 * n + 2 + 1 = 2 * n + 1 + 2 by ring,
        pow_add, pow_add (2:ℕ) (2 * n + 1), Nat.mul_mod, ih.1, Nat.mul_mod (2 ^ (2 * n + 1)), ih.2]
      decide
  constructor
  · rintro ⟨hp, k, rfl⟩
    have := (key k).2
    rw [hp, (h2 k).2] at this
    omega
  · rintro h
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' e
    · have := (key k).1
      rcases h with hp | ⟨hp, _⟩
      · rw [hp, h1] at this; omega
      · rw [hp, (h2 k).1] at this; omega
    · rcases h with hp | ⟨hp, he⟩
      · have := (key k).2
        rw [hp, h1] at this; omega
      · exfalso
        rw [Nat.even_add_one] at he
        exact he (even_two_mul k)
