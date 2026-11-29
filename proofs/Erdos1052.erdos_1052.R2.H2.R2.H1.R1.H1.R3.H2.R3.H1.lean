import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R3.H2.R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R3.H1 := by
  intro c a S hc ha hS heq
  have hodd : ∀ p ∈ S, p % 2 = 1 := by
    intro p hp
    obtain ⟨hpp, hnd⟩ := hS p hp
    rcases hpp.eq_two_or_odd with h | h
    · exfalso; apply hnd; subst h
      exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
    · exact h
  have h1 : (2 : ℕ) ^ ((S.filter (fun p => p % 4 = 3)).card + S.card) =
      ∏ p ∈ S, (if p % 4 = 3 then 4 else 2) := by
    have : ∀ p ∈ S, (if p % 4 = 3 then (4:ℕ) else 2) = 2 * (if p % 4 = 3 then 2 else 1) := by
      intro p _; split_ifs <;> rfl
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, pow_add, mul_comm]
  have h2 : (∏ p ∈ S, (if p % 4 = 3 then 4 else 2)) ∣ ∏ p ∈ S, (1 + p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have := hodd p hp
    split_ifs with h <;> omega
  have h3 : (2 : ℕ) ^ ((S.filter (fun p => p % 4 = 3)).card + S.card) ∣
      2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    rw [h1]
    refine dvd_trans (dvd_trans h2 (Dvd.intro_left _ rfl)) (dvd_of_eq (heq.trans ?_))
    ring
  have hcop : Nat.Coprime 2 (c * ∏ p ∈ S, p) := by
    apply Nat.Coprime.mul_right
    · exact (Nat.coprime_two_left).2 hc
    · apply Nat.Coprime.prod_right
      intro p hp
      have := hodd p hp
      exact (Nat.coprime_two_left).2 (Nat.odd_iff.2 this)
  have h4 := (Nat.Coprime.pow_left _ hcop).dvd_of_dvd_mul_right h3
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h4
