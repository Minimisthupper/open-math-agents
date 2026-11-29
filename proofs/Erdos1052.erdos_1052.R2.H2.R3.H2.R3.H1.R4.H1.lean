import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R4.H1 := by
  intro c a S hc ha b u Heads hS hP heq
  have hu : u ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro p _
    omega
  have hprod1 : ∀ p ∈ S, (1 + p) ≠ 0 := fun p _ => by omega
  have hodd : ¬ 2 ∣ c * ∏ p ∈ S, p := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with h | h
    · rcases hc with ⟨k, hk⟩
      omega
    · obtain ⟨p, hp, h2⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
      have h3 := (Finset.mem_Icc.mp (hS hp)).1
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2
      omega
  have hne : c * ∏ p ∈ S, p ≠ 0 := by
    intro h
    rw [h] at hodd
    exact hodd (dvd_zero 2)
  have key : u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 := by
    have h1 := congrArg (fun n => n.factorization 2) heq
    have e : (2 * b) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
      show (2 * (2 ^ a * c)) * (∏ p ∈ S, p) = _
      ring
    have h1 : (u * ∏ p ∈ S, (1 + p)).factorization 2 = ((2 * b) * (∏ p ∈ S, p)).factorization 2 := h1
    rw [e, Nat.factorization_mul hu (Finset.prod_ne_zero_iff.mpr hprod1),
      Nat.factorization_mul (by positivity) hne, Nat.factorization_prod hprod1,
      Nat.Prime.factorization_pow Nat.prime_two] at h1
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_finset_sum, Finset.sum_apply,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hodd] at h1
    simpa using h1
  refine ⟨key, ?_⟩
  have h5 : ∀ q ∈ Heads, 5 ≤ (1 + q).factorization 2 := by
    intro q hq
    have h32 : 2 ^ 5 ∣ 1 + q := (Finset.mem_filter.mp hq).2.2.1
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h32
  have h6 : Heads.card • 5 ≤ ∑ q ∈ Heads, (1 + q).factorization 2 :=
    Finset.card_nsmul_le_sum _ _ _ h5
  have h7 : ∑ q ∈ Heads, (1 + q).factorization 2 ≤ ∑ q ∈ S, (1 + q).factorization 2 :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  simp only [smul_eq_mul] at h6
  omega
