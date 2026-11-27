import Mathlib

namespace GoldbachFR9023

/-- 整数值的双向有限纤维计数，保留同一个底集。 -/
theorem integer_double_card_swap
    (S P : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] :
    (∑ p ∈ S, ((P.filter (R p)).card : ℤ))
      = ∑ q ∈ P, ((S.filter (fun p => R p q)).card : ℤ) := by
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_comm

/-- 一次和平方整除探针的精确有限分配。 -/
theorem weighted_sieve_identity (S P : Finset ℕ) (n : ℕ) :
    (∑ p ∈ S, ((2 : ℤ) - ((P.filter (fun q => q ∣ n - p)).card : ℤ)
      - ((P.filter (fun q => q ^ 2 ∣ n - p)).card : ℤ)))
      = (2 : ℤ) * (S.card : ℤ)
        - (∑ q ∈ P, ((S.filter (fun p => q ∣ n - p)).card : ℤ))
        - (∑ q ∈ P, ((S.filter (fun p => q ^ 2 ∣ n - p)).card : ℤ)) := by
  classical
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [integer_double_card_swap S P (fun p q => q ∣ n - p)]
  rw [integer_double_card_swap S P (fun p q => q ^ 2 ∣ n - p)]
  simp [mul_comm]

end GoldbachFR9023

/-- FR-9023 的完整冻结声明；不是重命名已接受项。 -/
theorem Conjectures.Goldbach.FiniteWeightedSieveSupportedRegion :
    let W := fun (z y s : ℕ) => let P := (Finset.Ico z y).filter Nat.Prime; (2:ℤ)-((P.filter (fun p => p∣s)).card:ℤ)-((P.filter (fun p => p^2∣s)).card:ℤ); let A := fun (n z : ℕ) => (Finset.range (n+1)).filter (fun p => p.Prime ∧ ¬ (p ∣ n) ∧ ((Finset.Ico 2 z).filter (fun q => Nat.Prime q ∧ q ∣ (n-p))) = ∅); ∀ (n z y : ℕ), 4≤n → 2<z → z<y → let A0 := Finset.filter (fun p => 2≤n-p) (A n z); let P := (Finset.Ico z y).filter Nat.Prime; (∑ p ∈ A0, W z y (n-p)) = (2:ℤ)*(A0.card:ℤ) - (∑ q ∈ P, ((Finset.filter (fun p => q ∣ n-p) A0).card:ℤ)) - (∑ q ∈ P, ((Finset.filter (fun p => q^2 ∣ n-p) A0).card:ℤ)) ∧ (∀ q ∈ P, q ∣ n → (Finset.filter (fun p => q ∣ n-p) A0) = ∅) := by
  classical
  dsimp only
  intro n z y _hn _hz _hzy
  constructor
  · exact GoldbachFR9023.weighted_sieve_identity _ _ n
  · intro q hq hqn
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpA0, hqnp⟩
    rcases Finset.mem_filter.mp hpA0 with ⟨hpA, _hp2⟩
    rcases Finset.mem_filter.mp hpA with ⟨hpRange, hpPrime, hpNotDvd, _hpSmall⟩
    have hp_le_n : p ≤ n := by
      have hp_lt : p < n + 1 := Finset.mem_range.mp hpRange
      omega
    have hqPrime : q.Prime := (Finset.mem_filter.mp hq).2
    have hsum : p + (n - p) = n := by omega
    have hnmod : n % q = 0 := Nat.mod_eq_zero_of_dvd hqn
    have hnsubmod : (n - p) % q = 0 := Nat.mod_eq_zero_of_dvd hqnp
    have hpmod : p % q = 0 := by
      have h := congrArg (fun t : ℕ => t % q) hsum
      simpa [Nat.add_mod, hnsubmod, hnmod] using h
    have hqp : q ∣ p := Nat.dvd_of_mod_eq_zero hpmod
    rcases (Nat.dvd_prime hpPrime).mp hqp with hqone | hqpEq
    · exact hqPrime.ne_one hqone
    · apply hpNotDvd
      simpa [hqpEq] using hqn

