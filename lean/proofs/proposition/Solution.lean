import Target

private noncomputable def ringEquivOverTwo (K : Type) [Field K] [CharP K 2]
    [Algebra (ZMod 2) K] : (K ≃+* K) ≃ (K ≃ₐ[ZMod 2] K) where
  toFun e :=
    { e with
      commutes' := by
        intro x
        have h : e.toRingHom.comp (algebraMap (ZMod 2) K) = algebraMap (ZMod 2) K :=
          Subsingleton.elim _ _
        exact DFunLike.congr_fun h x }
  invFun e := e.toRingEquiv
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_field_frobenius_exponents (m : ℕ) (K : Type)
    [Field K] [Fintype K] [CharP K 2] (hc : Fintype.card K = 2 ^ m) :
    ∃ exponent : (K ≃+* K) ≃ Fin m,
      ∀ (σ : K ≃+* K) (w : K), σ w = w ^ (2 ^ (exponent σ).val) := by
  classical
  let : Algebra (ZMod 2) K := ZMod.algebra K 2
  have hd : Module.finrank (ZMod 2) K = m := by
    apply Nat.pow_right_injective (by decide : 1 < 2)
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [ZMod.card, hc] at h
    exact h.symm
  let e : Fin (Module.finrank (ZMod 2) K) ≃ (K ≃ₐ[ZMod 2] K) :=
    Equiv.ofBijective _ (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod 2) K)
  refine ⟨(ringEquivOverTwo K).trans (e.symm.trans (finCongr hd)), ?_⟩
  intro σ w
  have he := DFunLike.congr_fun (e.apply_symm_apply (ringEquivOverTwo K σ)) w
  change
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) K ^
      (e.symm (ringEquivOverTwo K σ)).val) w = σ w at he
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card] at he
  exact he.symm

theorem finite_field_trace_inverse_preserved (m : ℕ) {K : Type} [Field K] (σ : K ≃+* K)
    (w : K) :
    (σ w ≠ 0 ∧ (∑ i ∈ Finset.range m, (σ w) ^ (2 ^ i : ℕ)) = 0 ∧
      (∑ i ∈ Finset.range m, (σ w)⁻¹ ^ (2 ^ i : ℕ)) = 0) ↔
    (w ≠ 0 ∧ (∑ i ∈ Finset.range m, w ^ (2 ^ i : ℕ)) = 0 ∧
      (∑ i ∈ Finset.range m, w⁻¹ ^ (2 ^ i : ℕ)) = 0) := by
  simp only [← map_inv₀ σ, ← map_pow, ← map_sum, map_eq_zero, ne_eq]


open Polynomial

private theorem pow_sub_one_dvd_of_dvd {d m : ℕ} (h : d ∣ m) :
    2 ^ d - 1 ∣ 2 ^ m - 1 := by
  rw [← Nat.gcd_eq_left h, ← Nat.pow_sub_one_gcd_pow_sub_one]
  exact Nat.gcd_dvd_right _ _

private theorem fixed_power_of_gcd {K : Type} [Field K] [Fintype K]
    (m j : ℕ) (hc : Fintype.card K = 2 ^ m) {w : K} (hw : w ≠ 0) :
    w ^ (2 ^ j) = w ↔ w ^ (2 ^ (Nat.gcd m j)) = w := by
  have reduce (k : ℕ) : w ^ (2 ^ k) = w ↔ w ^ (2 ^ k - 1) = 1 := by
    conv_lhs => rw [show 2 ^ k = (2 ^ k - 1) + 1 by
      have := Nat.two_pow_pos k
      omega, pow_succ]
    calc
      w ^ (2 ^ k - 1) * w = w ↔ w ^ (2 ^ k - 1) * w = 1 * w := by simp
      _ ↔ _ := mul_left_inj' hw
  have hm : orderOf w ∣ 2 ^ m - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← hc]
    exact FiniteField.pow_card_sub_one_eq_one w hw
  simp_rw [reduce, ← orderOf_dvd_iff_pow_eq_one, ← Nat.pow_sub_one_gcd_pow_sub_one]
  constructor
  · exact Nat.dvd_gcd hm
  · exact fun h => h.trans (Nat.gcd_dvd_right _ _)

private theorem fixed_poly_dvd {d m : ℕ} (h : d ∣ m) :
    (X ^ (2 ^ d) - X : (ZMod 2)[X]) ∣ (X ^ (2 ^ m) - X) := by
  have factor (k : ℕ) :
      (X ^ (2 ^ k) - X : (ZMod 2)[X]) = (X ^ (2 ^ k - 1) - 1) * X := by
    rw [sub_mul, one_mul, ← pow_succ]
    congr 2
    have := Nat.two_pow_pos k
    omega
  rw [factor, factor]
  apply mul_dvd_mul_right
  obtain ⟨q, hq⟩ := pow_sub_one_dvd_of_dvd h
  rw [hq, pow_mul]
  simpa only [one_pow] using sub_dvd_pow_sub_pow ((X : (ZMod 2)[X]) ^ (2 ^ d - 1)) 1 q

private theorem aeval_gcd_iff {K : Type} [Field K] [Algebra (ZMod 2) K]
    (p q : (ZMod 2)[X]) (w : K) :
    aeval w (EuclideanDomain.gcd p q) = 0 ↔ aeval w p = 0 ∧ aeval w q = 0 := by
  classical
  simp only [aeval_def, eval₂_eq_eval_map]
  rw [← gcd_map]
  exact isRoot_gcd_iff_isRoot_left_right

private theorem evaluate_reciprocal_trace {K : Type} [Field K] [Algebra (ZMod 2) K]
    {m : ℕ} {w : K} (hw : w ≠ 0) :
    aeval w (∑ i ∈ Finset.range m, (X : (ZMod 2)[X]) ^ (2 ^ (m - 1) - 2 ^ i)) =
      w ^ (2 ^ (m - 1)) * ∑ i ∈ Finset.range m, w⁻¹ ^ (2 ^ i) := by
  simp only [map_sum, map_pow, aeval_X, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : 2 ^ i ≤ 2 ^ (m - 1) :=
    Nat.pow_le_pow_right (by decide) (by have := Finset.mem_range.mp hi; omega)
  nth_rw 2 [← Nat.sub_add_cancel h]
  rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hw, one_pow, mul_one]

private theorem reciprocal_trace_at_zero {K : Type} [Field K] [Algebra (ZMod 2) K]
    {m : ℕ} (hm : 0 < m) :
    aeval (0 : K) (∑ i ∈ Finset.range m, (X : (ZMod 2)[X]) ^ (2 ^ (m - 1) - 2 ^ i)) = 1 := by
  simp only [map_sum, map_pow, aeval_X]
  refine Finset.sum_eq_single (m - 1) ?_ ?_ |>.trans ?_
  · intro i hi hneq
    have hi' := Finset.mem_range.mp hi
    have hh : 2 ^ i < 2 ^ (m - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact zero_pow (Nat.sub_pos_of_lt hh).ne'
  · intro hh
    exact (hh (Finset.mem_range.mpr (by omega))).elim
  · simp

theorem finite_field_trace_fixed_count (m j : ℕ) (K : Type)
    [Field K] [Fintype K] [CharP K 2] (hm : 0 < m)
    (hc : Fintype.card K = 2 ^ m) :
    let trace := fun w : K => ∑ i ∈ Finset.range m, w ^ (2 ^ i)
    let tracePoly : (ZMod 2)[X] := ∑ i ∈ Finset.range m, X ^ (2 ^ i)
    let reciprocal : (ZMod 2)[X] :=
      ∑ i ∈ Finset.range m, X ^ (2 ^ (m - 1) - 2 ^ i)
    let fixed : (ZMod 2)[X] := X ^ (2 ^ (Nat.gcd m j)) - X
    Nat.card {w : K // (w ≠ 0 ∧ trace w = 0 ∧ trace w⁻¹ = 0) ∧ w ^ (2 ^ j) = w} =
      (EuclideanDomain.gcd (EuclideanDomain.gcd fixed tracePoly) reciprocal).natDegree := by
  classical
  let : Algebra (ZMod 2) K := ZMod.algebra K 2
  dsimp only
  let d := Nat.gcd m j
  let fixed : (ZMod 2)[X] := X ^ (2 ^ d) - X
  let tracePoly : (ZMod 2)[X] := ∑ i ∈ Finset.range m, X ^ (2 ^ i)
  let reciprocal : (ZMod 2)[X] := ∑ i ∈ Finset.range m, X ^ (2 ^ (m - 1) - 2 ^ i)
  let g := EuclideanDomain.gcd (EuclideanDomain.gcd fixed tracePoly) reciprocal
  change Nat.card _ = g.natDegree
  have hdiv : g ∣ fixed :=
    (EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
  have hd : d ≠ 0 := by
    intro h
    have hn := Nat.gcd_dvd_left m j
    dsimp [d] at h
    have hz : m = 0 := by simpa [h] using hn
    exact hm.ne' hz
  have hsep : g.Separable :=
    (galois_poly_separable 2 (2 ^ d) (dvd_pow (dvd_refl 2) hd)).of_dvd hdiv
  have hfull : Splits ((X ^ (2 ^ m) - X : (ZMod 2)[X]).map (algebraMap (ZMod 2) K)) := by
    rw [← hc]
    exact FiniteField.splits_X_pow_card_sub_X 2
  have hn : (X ^ (2 ^ m) - X : (ZMod 2)[X]) ≠ 0 :=
    (galois_poly_separable 2 (2 ^ m) (dvd_pow (dvd_refl 2) hm.ne')).ne_zero
  have hg : Splits (g.map (algebraMap (ZMod 2) K)) :=
    hfull.of_dvd ((Polynomial.map_ne_zero_iff (algebraMap (ZMod 2) K).injective).mpr hn)
      (Polynomial.map_dvd _ (hdiv.trans (fixed_poly_dvd (Nat.gcd_dvd_left m j))))
  have hset (w : K) :
      ((w ≠ 0 ∧ (∑ i ∈ Finset.range m, w ^ (2 ^ i : ℕ)) = 0 ∧
        (∑ i ∈ Finset.range m, w⁻¹ ^ (2 ^ i : ℕ)) = 0) ∧ w ^ (2 ^ j) = w) ↔
        w ∈ g.rootSet K := by
    rw [mem_rootSet_of_ne hsep.ne_zero]
    simp only [g, aeval_gcd_iff, fixed, tracePoly, map_sub, map_sum, map_pow, aeval_X, sub_eq_zero]
    by_cases hw : w = 0
    · subst w
      simp [reciprocal, reciprocal_trace_at_zero hm]
    · rw [show aeval w reciprocal =
          w ^ (2 ^ (m - 1)) * ∑ i ∈ Finset.range m, w⁻¹ ^ (2 ^ i) from
          evaluate_reciprocal_trace hw]
      rw [mul_eq_zero, or_iff_right (pow_ne_zero _ hw), fixed_power_of_gcd m j hc hw]
      tauto
  rw [Nat.card_congr (Equiv.subtypeEquivRight hset), Nat.card_eq_fintype_card]
  exact card_rootSet_eq_natDegree hsep hg


theorem wishpool_solution : wishpool_target_prop := by
  intro m K _ _ _ hm _ hc
  refine ⟨finite_field_frobenius_exponents m K hc, ?_, ?_⟩
  · intro σ w
    exact finite_field_trace_inverse_preserved m σ w
  · intro j
    exact finite_field_trace_fixed_count m j K (by omega) hc
