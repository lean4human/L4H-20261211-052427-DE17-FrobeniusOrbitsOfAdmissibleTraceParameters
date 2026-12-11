import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) (K : Type) [Field K] [Fintype K] [CharP K 2],
    5 ≤ m → Odd m → Fintype.card K = 2 ^ m →
    let trace := fun w : K => Finset.sum (Finset.range m) (fun i => w ^ (2 ^ i))
    let admissible := fun w : K => w ≠ 0 ∧ trace w = 0 ∧ trace (w⁻¹) = 0
    let tracePolynomial : Polynomial (ZMod 2) :=
      Finset.sum (Finset.range m) (fun i => Polynomial.X ^ (2 ^ i))
    let reciprocalTracePolynomial : Polynomial (ZMod 2) :=
      Finset.sum (Finset.range m) (fun i => Polynomial.X ^ (2 ^ (m - 1) - 2 ^ i))
    (∃ exponent : (K ≃+* K) ≃ Fin m,
      ∀ (σ : K ≃+* K) (w : K), σ w = w ^ (2 ^ (exponent σ).val)) ∧
    (∀ (σ : K ≃+* K) (w : K), admissible (σ w) ↔ admissible w) ∧
    ∀ j : ℕ,
      let fixedPolynomial : Polynomial (ZMod 2) :=
        Polynomial.X ^ (2 ^ (Nat.gcd m j)) - Polynomial.X
      Nat.card {w : K // admissible w ∧ w ^ (2 ^ j) = w} =
        (EuclideanDomain.gcd
          (EuclideanDomain.gcd fixedPolynomial tracePolynomial)
          reciprocalTracePolynomial).natDegree
