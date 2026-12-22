import Target


open scoped BigOperators Matrix ComplexOrder

noncomputable def scaledRankOne (v : Fin 4 → ℂ) : FourMat :=
  fun i j => (2/5 : ℂ) * v i * star (v j)

lemma rankOne_psd (v : Fin 4 → ℂ) : (scaledRankOne v).PosSemidef := by
  have h := (Matrix.posSemidef_vecMulVec_self_star v).smul (show (0:ℝ) ≤ 2/5 by norm_num)
  convert h using 1
  ext i j
  change (2/5:ℂ)*v i*star (v j) = ((2/5:ℝ) : ℂ)*(v i*star (v j))
  push_cast
  ring

lemma rankOne_summand (v : Fin 4 → ℂ) (hfirst : v 0 = 1/2)
    (A B : FourMat) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAB : A+B = (2:ℂ) • scaledRankOne v) :
    ∃ c : ℂ, A = c • scaledRankOne v := by
  classical
  have hcol (j : Fin 4) : ∀ i : Fin 4, A i j = (2 * star (v j)) * A i 0 := by
    let x : Fin 4 → ℂ := Pi.single j 1 - (2*star (v j)) • Pi.single 0 1
    have haction (M : FourMat) (i : Fin 4) :
        (M *ᵥ x) i = M i j - (2*star (v j))*M i 0 := by
      simp [x, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Matrix.col, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hzero : scaledRankOne v *ᵥ x = 0 := by
      ext i
      rw [haction]
      simp [scaledRankOne, hfirst]
      ring
    have hsum : A *ᵥ x + B *ᵥ x = 0 := by
      rw [← Matrix.add_mulVec, hAB, Matrix.smul_mulVec, hzero, smul_zero]
    have hquad : star x ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ (B *ᵥ x) = 0 := by
      rw [← dotProduct_add, hsum]
      simp
    have hquadA : star x ⬝ᵥ (A *ᵥ x) = 0 := by
      apply le_antisymm _ (hA.dotProduct_mulVec_nonneg x)
      rw [add_comm] at hquad
      exact le_of_add_le_of_nonneg_right hquad.le (hB.dotProduct_mulVec_nonneg x)
    have hx := hA.dotProduct_mulVec_zero_iff.mp hquadA
    intro i
    have e := congrFun hx i
    rw [haction] at e
    exact sub_eq_zero.mp e
  have hcol0 (i : Fin 4) : A i 0 = 2 * v i * A 0 0 := by
    calc
      A i 0 = star (A 0 i) := (hA.isHermitian.apply i 0).symm
      _ = _ := by
        rw [hcol i 0]
        simp only [star_mul, star_star, hA.isHermitian.apply 0 0, star_ofNat]
        ring
  refine ⟨10*A 0 0, ?_⟩
  ext i j
  rw [hcol j i, hcol0 i, Matrix.smul_apply, smul_eq_mul]
  unfold scaledRankOne
  ring



open scoped BigOperators Matrix ComplexOrder

lemma ten_primitive : IsPrimitiveRoot tenRoot 10 := by
  unfold tenRoot
  simpa using Complex.isPrimitiveRoot_exp 10 (by decide)

lemma ten_pow : tenRoot ^ 10 = 1 := ten_primitive.pow_eq_one

lemma ten_ne_zero : tenRoot ≠ 0 := by
  intro h
  have hp := ten_pow
  simp [h] at hp

lemma ten_star : star tenRoot = tenRoot ^ 9 := by
  have h := Complex.inv_eq_conj (ten_primitive.norm'_eq_one (by decide))
  change tenRoot⁻¹ = star tenRoot at h
  rw [← h]
  calc
    tenRoot⁻¹ = tenRoot⁻¹ * 1 := by simp
    _ = tenRoot⁻¹ * tenRoot^10 := by rw [ten_pow]
    _ = tenRoot^9 := by
      rw [show tenRoot^10 = tenRoot * tenRoot^9 by rw [← pow_succ']]
      rw [← mul_assoc, inv_mul_cancel₀ ten_ne_zero, one_mul]

lemma ten_mod (m : ℕ) : tenRoot ^ m = tenRoot ^ (m % 10) := by
  conv_lhs => rw [← Nat.mod_add_div m 10]
  rw [pow_add, pow_mul, ten_pow, one_pow, mul_one]

lemma ten_mul_mod (a m : ℕ) : tenRoot ^ (a*m) = tenRoot ^ (a*(m%10)) := by
  rw [Nat.mul_comm a m, pow_mul, ten_mod m, ← pow_mul, Nat.mul_comm]

lemma fourier_sum (m : ℕ) :
    (∑ a : Fin 10, tenRoot^(a.val*m)) = if 10 ∣ m then (10 : ℂ) else 0 := by
  classical
  calc
    (∑ a : Fin 10, tenRoot^(a.val*m)) = ∑ a : Fin 10, (tenRoot^m)^a.val := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← pow_mul, Nat.mul_comm]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range]
      by_cases hm : 10 ∣ m
      · rw [(ten_primitive.pow_eq_one_iff_dvd m).2 hm]
        simp [hm]
      · have ne : tenRoot^m ≠ 1 := fun h => hm ((ten_primitive.pow_eq_one_iff_dvd m).1 h)
        have hp : (tenRoot^m)^10 = 1 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul, ten_pow, one_pow]
        have e := geom_sum_mul (tenRoot^m) 10
        rw [hp, sub_self] at e
        rw [show (if 10 ∣ m then (10 : ℂ) else 0) = 0 by simp [hm]]
        exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ne)

def effectFrequency (i j : Fin 4) : ℕ := (tenExponent i + 9*tenExponent j) % 10

lemma effect_formula (a : Fin 10) (i j : Fin 4) :
    tenEffect a i j = tenRoot^(a.val*effectFrequency i j)/10 := by
  unfold tenEffect tenVector effectFrequency
  rw [star_div₀, star_pow, ten_star]
  norm_num
  rw [← pow_mul]
  have h : tenRoot^(a.val*tenExponent i)*tenRoot^((a.val*tenExponent j)*9) =
      tenRoot^(a.val*(tenExponent i+9*tenExponent j)) := by
    rw [← pow_add]
    congr 1
    ring
  rw [← ten_mul_mod a.val (tenExponent i+9*tenExponent j)]
  linear_combination (1/10 : ℂ) * h

lemma symmetric_formula (a : Fin 10) (i j : Fin 4) :
    tenSymmetric a i j = tenRoot^(a.val*(tenExponent i+tenExponent j))/10 := by
  unfold tenSymmetric tenVector
  rw [Nat.mul_add, pow_add]
  ring

lemma freq_zero_iff (i j : Fin 4) : effectFrequency i j = 0 ↔ i=j := by
  fin_cases i <;> fin_cases j <;> decide

lemma freq_lt (i j : Fin 4) : effectFrequency i j < 10 := Nat.mod_lt _ (by decide)

lemma freq_surj (m : Fin 10) : ∃ i j : Fin 4, effectFrequency i j = m.val := by
  fin_cases m <;> decide

lemma ten_vector_norm (a : Fin 10) : ∑ i, Complex.normSq (tenVector a i) = 1 := by
  have hr (i : Fin 4) : Complex.normSq (tenVector a i) = 1/4 := by
    rw [Complex.normSq_eq_norm_sq, tenVector, norm_div, norm_pow,
      ten_primitive.norm'_eq_one (by decide)]
    norm_num
  simp [hr]

lemma ten_effect_normalized : ∑ a, tenEffect a = 1 := by
  classical
  ext i j
  simp only [Matrix.sum_apply, effect_formula, ← Finset.sum_div, fourier_sum]
  by_cases h : i=j
  · rw [(freq_zero_iff i j).2 h]
    simp [h, Matrix.one_apply]
  · have hn : ¬ 10 ∣ effectFrequency i j := by
      have hl := freq_lt i j
      have hne := mt (freq_zero_iff i j).1 h
      omega
    simp [hn, h]

lemma ten_symmetric_dependent : ¬ LinearIndependent ℂ tenSymmetric := by
  classical
  intro h
  let c : Fin 10 → ℂ := fun a => tenRoot^(a.val*2)
  have hc : ∑ a, c a • tenSymmetric a = 0 := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, symmetric_formula, Matrix.zero_apply, c]
    have e (a : Fin 10) : tenRoot^(a.val*2)*(tenRoot^(a.val*(tenExponent i+tenExponent j))/10) =
      tenRoot^(a.val*(2+tenExponent i+tenExponent j))/10 := by
      rw [← mul_div_assoc, ← pow_add]
      congr 2
      ring
    simp_rw [e, ← Finset.sum_div, fourier_sum]
    have hn : ¬ 10 ∣ (2+tenExponent i+tenExponent j) := by
      fin_cases i <;> fin_cases j <;> decide
    simp [hn]
  have q := Fintype.linearIndependent_iff.mp h c hc 0
  norm_num [c] at q

lemma fourier_injective (c : Fin 10 → ℂ)
    (hc : ∀ m : Fin 10, ∑ b : Fin 10, c b * tenRoot^(b.val*m.val) = 0) :
    ∀ a, c a = 0 := by
  classical
  intro a
  have hz : (∑ m : Fin 10, tenRoot^(m.val*(10-a.val)) *
      (∑ b : Fin 10, c b * tenRoot^(b.val*m.val))) = 0 := by simp [hc]
  have heq : (∑ m : Fin 10, tenRoot^(m.val*(10-a.val)) *
      (∑ b : Fin 10, c b * tenRoot^(b.val*m.val))) =
      ∑ b : Fin 10, c b * (∑ m : Fin 10, tenRoot^(m.val*(b.val+10-a.val))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro m _
    calc
      tenRoot^(m.val*(10-a.val))*(c b*tenRoot^(b.val*m.val)) =
          c b*(tenRoot^(m.val*(10-a.val))*tenRoot^(b.val*m.val)) := by ring
      _ = _ := by
        rw [← pow_add]
        congr 2
        rw [Nat.mul_comm b.val m.val, ← Nat.mul_add]
        congr 1
        omega
  rw [heq] at hz
  simp_rw [fourier_sum] at hz
  have hsingle : (∑ b : Fin 10, c b * (if 10 ∣ b.val+10-a.val then (10:ℂ) else 0)) = c a * 10 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      have ne : b.val ≠ a.val := fun h => hba (Fin.ext h)
      have hn : ¬ 10 ∣ b.val+10-a.val := by omega
      simp [hn]
    · simp
  rw [hsingle] at hz
  exact (mul_eq_zero.mp hz).resolve_right (by norm_num)

lemma ten_effect_independent : LinearIndependent ℂ tenEffect := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply fourier_injective c
  intro m
  obtain ⟨i,j,hij⟩ := freq_surj m
  have q := congrArg (fun M : FourMat => M i j) hc
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, effect_formula, hij, Matrix.zero_apply] at q
  simp_rw [← mul_div_assoc, ← Finset.sum_div] at q
  exact (div_eq_zero_iff.mp q).resolve_right (by norm_num)


lemma ten_psd (a : Fin 10) : (tenEffect a).PosSemidef :=
  rankOne_psd (tenVector a)

lemma ten_first (a : Fin 10) : tenVector a 0 = 1/2 := by
  norm_num [tenVector, tenExponent]

lemma ten_extremal : tenExtremal tenEffect := by
  classical
  intro A B hA hB hAB
  have hpart (A B : Fin 10 → FourMat) (hA : tenMeasurement A) (hB : tenMeasurement B)
      (hAB : ∀ a, A a + B a = (2:ℂ) • tenEffect a) : A = tenEffect := by
    have hc (a : Fin 10) : ∃ c : ℂ, A a = c • tenEffect a :=
      rankOne_summand (tenVector a) (ten_first a) (A a) (B a) (hA.1 a) (hB.1 a) (hAB a)
    choose c hc using hc
    have hsum : (∑ a, (c a - 1) • tenEffect a) = 0 := by
      simp_rw [sub_smul, one_smul, Finset.sum_sub_distrib, ← hc]
      rw [hA.2, ten_effect_normalized, sub_self]
    have hzero := Fintype.linearIndependent_iff.mp ten_effect_independent _ hsum
    funext a
    rw [hc a, sub_eq_zero.mp (hzero a), one_smul]
  exact ⟨hpart A B hA hB hAB, hpart B A hB hA (by intro a; rw [add_comm]; exact hAB a)⟩

theorem wishpool_solution : wishpool_target_prop :=
  ⟨ten_vector_norm, ⟨ten_psd, ten_effect_normalized⟩, ten_extremal, ten_symmetric_dependent⟩


