import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R2.H1 := by
  intro c a S hc ha hS h
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2c : ¬ 2 ∣ c := by
    rcases hc with ⟨k, rfl⟩; omega
  have hn0 : 2 ^ a * c ≠ 0 := by positivity
  have hmem : 2 ∈ (2 ^ a * c).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c, hn0⟩
  have hfac : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0, Nat.Prime.factorization_pow Nat.prime_two]
    simp [Nat.factorization_eq_zero_of_not_dvd h2c]
  have hd : 1 + 2 ^ a ∣ ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) := by
    have := Finset.dvd_prod_of_mem (fun p => 1 + p ^ (2 ^ a * c).factorization p) hmem
    simpa [hfac] using this
  have hd2 : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have h3 : 1 + 2 ^ a ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
      rw [← h]; exact Dvd.dvd.mul_right hd _
    have e : 2 ^ (a + 1) * (c * ∏ p ∈ S, p) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by ring
    rw [e, add_comm]; exact h3
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact ⟨2 ^ (a - 1), by
      have : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
      omega⟩
  exact hcop.dvd_of_dvd_mul_left hd2
