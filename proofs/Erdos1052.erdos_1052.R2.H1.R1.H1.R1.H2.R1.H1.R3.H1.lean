import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R3.H1
  intro p e
  constructor
  · rintro ⟨hp, k, rfl⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp, pow_succ, pow_mul]
    norm_num [Nat.mul_mod, Nat.pow_mod]
  · rintro (hp | ⟨hp, k, rfl⟩)
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp]
      simp
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp, ← two_mul, pow_mul]
      norm_num [Nat.pow_mod]
