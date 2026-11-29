import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R4.H1 := by
  intro c a S hc ha b u d E hS hp heq
  have hu : u ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p _
    omega
  have h1 : ∀ p ∈ S, 1 + p ≠ 0 := fun p _ => by omega
  have hP1 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr h1
  have hodd : ¬ 2 ∣ c * ∏ p ∈ S, p := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with h | h
    · rcases hc with ⟨k, rfl⟩
      omega
    · obtain ⟨q, hq, h2⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp q hq).1).mp h2
      subst this
      exact (hp 2 hq).2 (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c)
  have hm0 : c * ∏ p ∈ S, p ≠ 0 := fun h => hodd (h ▸ dvd_zero 2)
  have hrw : (2 * b) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    show (2 * (2 ^ a * c)) * (∏ p ∈ S, p) = _
    ring
  have key := congrArg (fun n => n.factorization 2) heq
  rw [hrw, Nat.factorization_mul hu hP1, Nat.factorization_mul (by positivity) hm0,
    Nat.factorization_prod h1, Nat.Prime.factorization_pow Nat.prime_two] at key
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.finset_sum_apply,
    Nat.factorization_eq_zero_of_not_dvd hodd, add_zero] at key
  refine ⟨key, ?_⟩
  have h5 : E.card • 5 ≤ ∑ p ∈ E, (1 + p).factorization 2 := by
    apply Finset.card_nsmul_le_sum
    intro q hq
    have h32 : 2 ^ 5 ∣ 1 + q := (Finset.mem_filter.mp hq).2.2
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h32
  have hsub : ∑ p ∈ E, (1 + p).factorization 2 ≤ ∑ p ∈ S, (1 + p).factorization 2 :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  simp only [smul_eq_mul] at h5
  omega
