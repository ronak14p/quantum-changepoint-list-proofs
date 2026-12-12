import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
noncomputable section
namespace Change

-- Slot x is moved right by h exactly when it lies after cut c.
def slot (c h x : ℕ) := x + if c < x then h else 0

theorem monotone_slot (c h : ℕ) : StrictMono (slot c h) := by
  intro x y xy
  unfold slot
  split <;> split <;> omega

def hit (a b : ℕ) : ℝ := if a = b then 1 else 0

def count (k c h d : ℕ) : ℝ :=
  ∑ x ∈ range k, ∑ y ∈ range k, hit (slot c h x + d) (slot c h y)

def stay (k d : ℕ) : ℝ := ↑(k-d) * ((k:ℝ) - 1 - d)
def cross (k d : ℕ) : ℝ := ↑(k-d) * (d:ℝ)
def shifted (k d h : ℕ) : ℝ := if h ≤ d then cross k (d-h) else 0

lemma cut_count {k x y : ℕ} (hxy : x ≤ y) (hy : y < k) (h d : ℕ) :
    (∑ c ∈ range (k-1), hit (slot c h x + d) (slot c h y)) =
      ((k:ℝ)-1-(y-x:ℕ)) * hit d (y-x) + ((y-x:ℕ):ℝ) * hit d (y-x+h) := by
  conv_lhs =>
    rw [show k-1 = x + ((y-x)+(k-1-y)) by omega, sum_range_add, sum_range_add]
  have a : ∀ c ∈ range x, hit (slot c h x + d) (slot c h y) = hit d (y-x) := by
    intro c hc
    simp only [mem_range] at hc
    simp only [slot, hit]
    split_ifs <;> first | rfl | omega
  have b : ∀ c ∈ range (y-x), hit (slot (x+c) h x + d) (slot (x+c) h y) =
      hit d (y-x+h) := by
    intro c hc
    simp only [mem_range] at hc
    simp only [slot, hit]
    split_ifs <;> first | rfl | omega
  have e : ∀ c ∈ range (k-1-y), hit (slot (x+(y-x+c)) h x + d)
      (slot (x+(y-x+c)) h y) = hit d (y-x) := by
    intro c _
    simp only [slot, hit]
    split_ifs <;> first | rfl | omega
  rw [sum_congr rfl a, sum_congr rfl b, sum_congr rfl e]
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hxy,
    Nat.cast_sub (show y ≤ k-1 by omega), Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  ring

lemma diagonal_sum (k d : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ range k, ∑ y ∈ range k, if x+d = y then f d else 0) =
    ((k-d:ℕ):ℝ) * f d := by
  simp only [sum_ite_eq, mem_range]
  have E : (range k).filter (fun x => x+d < k) = range (k-d) := by
    ext x
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, E, sum_const, card_range, nsmul_eq_mul]

lemma counts (k h d : ℕ) :
    (∑ c ∈ range (k-1), count k c h d) = stay k d + shifted k d h := by
  let A := fun t : ℕ => (k:ℝ)-1-t
  let B := fun t : ℕ => (t:ℝ)
  have onePair (x y : ℕ) (hy : y < k) :
      (∑ c ∈ range (k-1), hit (slot c h x + d) (slot c h y)) =
      (if x+d=y then A d else 0) + (if h ≤ d then
       (if x+(d-h)=y then B (d-h) else 0) else 0) := by
    by_cases xy : x ≤ y
    · rw [cut_count xy hy]
      unfold hit A B
      split_ifs <;> try omega
      all_goals
        try rw [show y-x=d by omega]
        try rw [show y-x=d-h by omega]
        simp
      rw [show d-h=d by omega]; ring
    · rw [sum_eq_zero (fun c _ => by
        have z := monotone_slot c h (show y < x by omega)
        unfold hit
        rw [if_neg (by omega)])]
      split_ifs <;> first | omega | simp
  unfold count
  rw [sum_comm]
  calc
    _ = ∑ x ∈ range k, ∑ y ∈ range k,
        ((if x+d=y then A d else 0) + (if h ≤ d then
        (if x+(d-h)=y then B (d-h) else 0) else 0)) := by
          refine sum_congr rfl (fun x _ => ?_)
          rw [sum_comm]
          exact sum_congr rfl (fun y hy => onePair x y (mem_range.mp hy))
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_irrel, sum_const_zero]
      rw [diagonal_sum k d A, diagonal_sum k (d-h) B]
      rfl

-- A geometric random variable clipped at n, defined with finite arithmetic.
def gap (r : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => (1-r) * f 0 + r * gap r n (fun h => f (h+1))

lemma gap_shift (r : ℝ) (n k d : ℕ) :
    gap r (n+1) (shifted k (d+1)) =
    (1-r) * cross k (d+1) + r * gap r n (shifted k d) := by
  rw [gap]
  simp [shifted]
  exact Or.inl rfl

lemma identity (k d : ℕ) (r : ℝ) (he : r*((k:ℝ)+1) = k-1) :
    stay k (d+1) + (1-r)*cross k (d+1) = r*stay k d := by
  by_cases w : d < k
  · unfold stay cross
    rw [Nat.cast_sub (show d+1 ≤ k by omega), Nat.cast_sub w.le, Nat.cast_add, Nat.cast_one]
    have m := congrArg (fun x : ℝ => ((k:ℝ) - d - 1)*x) he
    linarith
  · simp [stay, cross, Nat.sub_eq_zero_of_le (show k ≤ d by omega),
      Nat.sub_eq_zero_of_le (show k ≤ d+1 by omega)]

theorem recurrence (r : ℝ) (k : ℕ) (he : r*((k:ℝ)+1) = k-1)
    (d n : ℕ) (dn : d ≤ n) :
    stay k d + gap r n (shifted k d) = k * ((k:ℝ)-1) * r^d := by
  induction d generalizing n with
  | zero =>
    have z (m : ℕ) (f : ℕ → ℝ) (hf : ∀ h, f h = 0) : gap r m f = 0 := by
      induction m generalizing f with
      | zero => exact hf 0
      | succ m ih => rw [gap, hf, ih _ (fun _ => hf _)]; ring
    rw [z _ _ (by intro h; simp [shifted,cross])]
    simp [stay]
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [gap_shift, ← add_assoc, identity k d r he, ← mul_add, ih n (by omega), pow_succ]
      ring

lemma gap_plus (r a : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    gap r n (fun h => a + f h) = a + gap r n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [gap, gap, ih (fun h => f (h+1))]
    ring

theorem pattern_law (k n d : ℕ) (r : ℝ) (he : r*((k:ℝ)+1) = k-1) (hd : d ≤ n) :
    gap r n (fun h => ∑ c ∈ range (k-1), count k c h d) =
    k * ((k:ℝ)-1) * r^d := by
  simp_rw [counts]
  rw [gap_plus, recurrence r k he d n hd]
end Change
