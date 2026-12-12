import Bound
open Finset
noncomputable section
namespace Change

-- k sites in a window. Outside it the tensor factors are fixed.
abbrev Word (k : ℕ) := Fin k → Bool
def splice {k : ℕ} (i : ℕ) (x y : Word k) : Word k :=
  fun j => if j.val < i then x j else y j
def front (k i : ℕ) : Word k := splice i (fun _ => true) (fun _ => false)

-- Real parts of matrix elements of the effects in the product family.
-- This is the two-vector quadratic test after transposing the first i sites.
structure Tests (k : ℕ) (r : ℝ) (s : Finset ℕ) (E : ℕ → Word k → Word k → ℝ) : Prop where
  pos : ∀ o ∈ s, ∀ x, 0 ≤ E o x x
  norm : ∀ x, ∑ o ∈ s, E o x x = 1
  edge : (∑ o ∈ s, E o (fun _ => false) (fun _ => true)) = r^k
  ppt : ∀ o ∈ s, ∀ i ≤ k, ∀ x y : Word k, ∀ t : ℝ,
    0 ≤ E o (splice i y x) (splice i y x) - 2*t*E o x y +
        t^2*E o (splice i x y) (splice i x y)

variable {k : ℕ} {r : ℝ} {s : Finset ℕ} {E : ℕ → Word k → Word k → ℝ}
def err (s : Finset ℕ) (E : ℕ → Word k → Word k → ℝ) (L : ℕ → Finset ℕ) (i : ℕ) :=
  ∑ o ∈ s, if i ∈ L o then 0 else E o (front k i) (front k i)

theorem window (h : Tests k r s E) (L : ℕ → Finset ℕ) (size : ∀ o ∈ s, (L o).card ≤ k) :
    (r^k)^2 ≤ ((k:ℝ)+1) * ∑ i ∈ range (k+1), err s E L i := by
  classical
  have ex : ∀ o, ∃ i, i ≤ k ∧ (o ∈ s → i ∉ L o) := by
    intro o
    by_cases ho : o ∈ s
    · by_contra! bad
      have sub : range (k+1) ⊆ L o := by
        intro i hi
        have a := bad i (by simp only [mem_range] at hi; omega)
        tauto
      have ct := (card_le_card sub).trans (size o ho)
      rw [card_range] at ct
      omega
    · exact ⟨0, Nat.zero_le _, fun z => False.elim (ho z)⟩
  choose f hf using ex
  let X : Word k := fun _ => false
  let Y : Word k := fun _ => true
  let p := fun o => E o (front k (f o)) (front k (f o))
  let b := fun i => splice i X Y
  let q := fun o => E o (b (f o)) (b (f o))
  have fp (o : ℕ) : f o ∈ range (k+1) := mem_range.mpr (Nat.lt_succ_of_le (hf o).1)
  have ep : ∑ o ∈ s, p o ≤ ∑ i ∈ range (k+1), err s E L i := by
    unfold err
    rw [sum_comm]
    refine sum_le_sum (fun o ho => ?_)
    calc
      p o = if f o ∈ L o then 0 else E o (front k (f o)) (front k (f o)) :=
        (if_neg ((hf o).2 ho)).symm
      _ ≤ _ := single_le_sum (f := fun i => if i ∈ L o then 0 else E o (front k i) (front k i))
        (by intro i _; split; exact le_rfl; apply h.pos o ho) (fp o)
  have eq : ∑ o ∈ s, q o ≤ (k:ℝ)+1 := by
    calc
      _ ≤ ∑ o ∈ s, ∑ i ∈ range (k+1), E o (b i) (b i) :=
        sum_le_sum fun o ho => single_le_sum (f:=fun i => E o (b i) (b i))
          (fun i _ => h.pos o ho _) (fp o)
      _ = _ := by rw [sum_comm]; simp [h.norm]
  let t := r^k/((k:ℝ)+1)
  have e : ∑ o ∈ s, E o X Y = r^k := h.edge
  have z : 0 ≤ ∑ o ∈ s, (p o - 2*t*E o X Y + t^2*q o) :=
    sum_nonneg fun o ho => h.ppt o ho (f o) (hf o).1 X Y t
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, e] at z
  have lo : 2*t*r^k - t^2*((k:ℝ)+1) ≤ ∑ i ∈ range (k+1), err s E L i :=
    by linarith [mul_le_mul_of_nonneg_left eq (sq_nonneg t)]
  have u : 0 < (k:ℝ)+1 := by positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left lo u.le)
  unfold t
  field_simp
  ring

theorem robust (h : Tests k r s E) (L : ℕ → Finset ℕ) (size : ∀ o ∈ s, (L o).card ≤ k)
    (ε : ℝ) (he : ∀ i ≤ k, err s E L i ≤ ε) :
    (r^k)^2 ≤ ((k:ℝ)+1)^2 * ε := by
  have up := sum_le_sum (s := range (k+1)) (f := err s E L) (g := fun _ => ε)
    (by intro i hi; exact he i (Nat.le_of_lt_succ (mem_range.mp hi)))
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ] at up
  rw [sq ((k:ℝ)+1), mul_assoc]
  exact (window h L size).trans (mul_le_mul_of_nonneg_left up (by positivity))

theorem impossible (h : Tests k r s E) (hr : 0 < r)
    (L : ℕ → Finset ℕ) (size : ∀ o ∈ s, (L o).card ≤ k)
    (perfect : ∀ i ≤ k, err s E L i = 0) : False := by
  have z := robust h L size 0 (fun i hi => (perfect i hi).le)
  rw [mul_zero] at z
  exact (not_le_of_gt (by positivity)) z
end Change
