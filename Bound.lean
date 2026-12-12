import Width
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.GeomSum
open Finset
noncomputable section
namespace Change
def mass (n : ℕ) (A : Kernel) :=
  ∑ i ∈ range n, ∑ j ∈ range n, A (min i j) (max i j)
def tr (n : ℕ) (A : Kernel) := ∑ i ∈ range n, A i i

theorem witness {k n : ℕ} {A : Kernel} (ha : Width k n A) :
    mass n A ≤ k * tr n A := by
  induction ha with
  | atom s hs v hv =>
    have xy (i j : ℕ) : v (min i j) * v (max i j) = v i * v j := by
      rcases le_total i j with h|h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, mul_comm]
    unfold mass tr
    simp_rw [xy, ← mul_sum, ← sum_mul, ← sq]
    let t := (range n) ∩ s
    have sub : t ⊆ range n := inter_subset_left
    have v0 : ∀ i ∈ range n, i ∉ t → v i = 0 :=
      fun i hi out => hv i (fun h => out (mem_inter.mpr ⟨hi,h⟩))
    have ct : (t.card:ℝ) ≤ k := by
      exact_mod_cast (card_le_card (show t ⊆ s from inter_subset_right)).trans hs
    rw [← sum_subset sub v0,
      ← sum_subset sub (f:=fun i => v i ^ 2) (by intro i hi h; simp [v0 i hi h])]
    exact (sq_sum_le_card_mul_sum_sq ..).trans
      (mul_le_mul_of_nonneg_right ct (sum_nonneg (fun i _ => sq_nonneg _)))
  | add a b ia ib =>
    simp only [mass,tr,sum_add_distrib,mul_add] at *
    exact add_le_add ia ib
  | scale a hp _ ia =>
    simp only [mass,tr,← mul_sum] at *
    rw [mul_left_comm (k:ℝ)]
    exact mul_le_mul_of_nonneg_left ia hp
  | @eq A B _ e ia =>
    have em : mass n A = mass n B := by
      unfold mass
      refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
      apply e <;> simp only [mem_range] at * <;> omega
    have et : tr n A = tr n B :=
      sum_congr rfl (fun i hi => e i i le_rfl (mem_range.mp hi))
    rwa [← em, ← et]

lemma mass_next (n : ℕ) (r : ℝ) :
    mass (n+1) (toe r) = mass n (toe r) + 1 + 2*r*∑ j ∈ range n, r^j := by
  unfold mass toe
  rw [sum_range_succ']
  simp_rw [sum_range_succ' (n:=n) (f:=fun j => r^(max _ j - min _ j))]
  simp only [Nat.succ_max_succ, Nat.succ_min_succ, Nat.succ_sub_succ_eq_sub,
    Nat.zero_le, max_eq_left, min_eq_right, max_eq_right, min_eq_left,
    Nat.sub_zero, pow_zero, pow_succ, sum_add_distrib, ← sum_mul]
  ring

theorem exact_mass (n : ℕ) (r : ℝ) :
    (1-r)^2 * mass n (toe r) = n*(1-r)*(1+r) - 2*r*(1-r^n) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass_next, Nat.cast_succ, pow_succ r n]
    have h := congrArg (fun x : ℝ => 2*r*(1-r)*x) (geom_sum_mul_neg r n)
    linarith

theorem finite_bound {k n : ℕ} {r : ℝ} (w : Width k n (toe r)) :
    n * ((1+r) - k*(1-r)) * (1-r) ≤ 2*r*(1-r^n) := by
  have h := witness w
  simp [tr,toe] at h
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (1-r)), exact_mass n r]

theorem sharp {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    (∀ n : ℕ, Width k n (toe r)) ↔ r*((k:ℝ)+1) ≤ k-1 := by
  refine ⟨fun w => ?_, fun h _ => sufficient hk r hr h⟩
  rcases hu.eq_or_lt with e | e
  · subst r
    have h := witness (w (k+1))
    simp [mass,tr,toe] at h
    nlinarith
  by_contra! bad
  have p : 0 < ((1+r) - k*(1-r)) * (1-r) :=
    mul_pos (by linarith) (by linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt (2*r / (((1+r) - k*(1-r)) * (1-r)))
  have c := (div_lt_iff₀ p).mp hn
  linarith [finite_bound (w n), show 0 ≤ 2*r*r^n by positivity]
end Change
