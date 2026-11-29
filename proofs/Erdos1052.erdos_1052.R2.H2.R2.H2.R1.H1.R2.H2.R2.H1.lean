import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R2.H1 := by
  intro c a S hc ha hS h
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hn : 2 ^ a * c ≠ 0 := mul_ne_zero (by positivity) hc0
  have h2 : 2 ∈ (2 ^ a * c).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c, hn⟩
  have hc2 : ¬ 2 ∣ c := by
    rcases hc with ⟨k, rfl⟩
    omega
  have hf : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0]
    simp [Nat.factorization_eq_zero_of_not_dvd hc2, Nat.Prime.factorization_pow Nat.prime_two]
  have hd : (1 + 2 ^ (2 ^ a * c).factorization 2) ∣
      ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) :=
    Finset.dvd_prod_of_mem (fun p => 1 + p ^ (2 ^ a * c).factorization p) h2
  rw [hf] at hd
  have hd2 : (1 + 2 ^ a) ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have : 2 ^ (a + 1) * (c * ∏ p ∈ S, p) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by ring
    rw [this, ← h]
    exact Dvd.dvd.mul_right hd _
  have hodd : Odd (1 + 2 ^ a) := by
    refine ⟨2 ^ (a - 1), ?_⟩
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp [pow_succ]; ring
  have hcop : Nat.Coprime (1 + 2 ^ a) (2 ^ (a + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
  rw [add_comm]
  exact hcop.dvd_of_dvd_mul_left hd2
