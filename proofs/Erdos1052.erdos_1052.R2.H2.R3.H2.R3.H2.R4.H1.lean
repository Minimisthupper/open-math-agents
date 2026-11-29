import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4.H1 := by
  intro c a L S f hc ha b u hS hP heq hf hstep
  have hge : ∀ p ∈ S, 3 ≤ p := fun p hp => (Finset.mem_Icc.mp (hS hp)).1
  have hodd : ∀ p ∈ S, ¬ 2 ∣ p := by
    intro p hp h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2
    have := hge p hp
    omega
  have hu0 : u ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p _
    omega
  have hprod1 : ∀ p ∈ S, 1 + p ≠ 0 := by intro p _; omega
  have hP0 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hprod1
  have hS0 : (∏ p ∈ S, p) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have := hge p hp
    omega
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact absurd hc (by decide)
  have hb0 : b ≠ 0 := by
    have : 2 ^ a ≠ 0 := by positivity
    exact Nat.mul_ne_zero this hc0
  have hc2 : c.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr h)
  have hS2 : (∏ p ∈ S, p).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨p, hp, hd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h
    exact hodd p hp hd
  have hb2 : b.factorization 2 = a := by
    show (2 ^ a * c).factorization 2 = a
    rw [Nat.factorization_mul (by positivity) hc0, Nat.factorization_pow]
    simp [hc2, Nat.prime_two.factorization]
  have h1 : u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 := by
    have h := congrArg (fun n => n.factorization 2) heq
    rw [Nat.factorization_mul hu0 hP0, Nat.factorization_mul (by omega) hS0,
      Nat.factorization_mul (by norm_num) hb0, Nat.factorization_prod hprod1] at h
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_finset_sum, Finset.sum_apply] at h
    rw [hS2, hb2, Nat.prime_two.factorization] at h
    simp at h
    omega
  refine ⟨h1, ?_⟩
  have hdec : ∀ i < L, f (i + 1) < f i := by
    intro i hi
    obtain ⟨h32, hfi⟩ := hstep i hi
    have h3 := hge _ (hf i hi.le)
    have h5 : 5 ≤ (1 + f i).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h32)
    have : (1 + f i) / 2 ^ (1 + f i).factorization 2 ≤ (1 + f i) / 2 ^ 5 :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) h5) (by norm_num)
    rw [hfi] at this
    omega
  have hlt : ∀ j, j ≤ L → ∀ i < j, f j < f i := by
    intro j
    induction j with
    | zero => intro _ i hi; omega
    | succ j ih =>
      intro hj i hi
      have hd := hdec j (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · have := ih (by omega) i h
        omega
      · subst h; exact hd
  have hinj : Set.InjOn f (Finset.range L : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hlt j hj.le i h; omega
    · have := hlt i hi.le j h; omega
  have hsub : (Finset.range L).image f ⊆ S := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact hf i (Finset.mem_range.mp hi).le
  have hsum : 5 * L ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
    calc 5 * L = ∑ _i ∈ Finset.range L, 5 := by simp [mul_comm]
      _ ≤ ∑ i ∈ Finset.range L, (1 + f i).factorization 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        obtain ⟨h32, _⟩ := hstep i hi'
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h32)
      _ = ∑ p ∈ (Finset.range L).image f, (1 + p).factorization 2 :=
        (Finset.sum_image (f := fun p => (1 + p).factorization 2) hinj).symm
      _ ≤ ∑ p ∈ S, (1 + p).factorization 2 :=
        Finset.sum_le_sum_of_subset hsub
  omega
