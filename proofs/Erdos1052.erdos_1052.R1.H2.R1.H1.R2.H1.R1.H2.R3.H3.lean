import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R3.H3 := by
  intro n hn h
  have h1 : ∏ p ∈ n.primeFactors.erase 2, 2 ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    rw [Finset.mem_erase] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp.2
    have hodd : Odd p := hpp.odd_of_ne_two hp.1
    have : Odd (p ^ n.factorization p) := hodd.pow
    have := this.add_odd odd_one
    rw [add_comm]
    exact even_iff_two_dvd.mp this
  have h2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  rw [Finset.prod_const] at h1
  have h3 : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := h ▸ h1.trans h2
  have h4 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h3
  rw [Nat.factorization_mul (by norm_num) (by omega)] at h4
  simp [Nat.prime_two.factorization_self] at h4
  omega
