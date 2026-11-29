import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H2.R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R3.H1 := by
  intro c a S hc ha hS heq
  have hodd : ∀ p ∈ S, p % 2 = 1 := by
    intro p hp
    obtain ⟨hpp, hnd⟩ := hS p hp
    rcases hpp.eq_two_or_odd with h | h
    · exfalso
      apply hnd
      subst h
      exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
    · exact h
  have h1 : (∏ p ∈ S, (2 * (if p % 4 = 3 then 2 else 1))) ∣ ∏ p ∈ S, (1 + p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have := hodd p hp
    split_ifs with h <;> omega
  have h2 : (∏ p ∈ S, (2 * (if p % 4 = 3 then 2 else 1)))
      = 2 ^ ((S.filter (fun p => p % 4 = 3)).card + S.card) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_filter, Finset.prod_const]
    ring
  rw [h2] at h1
  have h3 : 2 ^ ((S.filter (fun p => p % 4 = 3)).card + S.card) ∣
      2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have : 2 ^ (a + 1) * (c * ∏ p ∈ S, p) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by ring
    rw [this, ← heq]
    exact Dvd.dvd.mul_left h1 _
  have hcop : Nat.Coprime (2 ^ ((S.filter (fun p => p % 4 = 3)).card + S.card)) (c * ∏ p ∈ S, p) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact (Nat.coprime_two_left).mpr hc
    · apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_two_left).mpr (Nat.odd_iff.mpr (hodd p hp))
  have h4 := hcop.dvd_of_dvd_mul_right h3
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h4
