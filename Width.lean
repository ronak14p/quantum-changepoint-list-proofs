import Pattern
open Finset
noncomputable section
namespace Change
abbrev Kernel := ℕ → ℕ → ℝ

-- Only the upper triangle 0 ≤ i ≤ j < n is read. The lower half is its reflection.
inductive Width (k n : ℕ) : Kernel → Prop where
  | atom (s : Finset ℕ) (hs : s.card ≤ k) (v : ℕ → ℝ)
      (hv : ∀ i, i ∉ s → v i = 0) : Width k n (fun i j => v i * v j)
  | add {A B} : Width k n A → Width k n B → Width k n (fun i j => A i j + B i j)
  | scale {A} (a : ℝ) : 0 ≤ a → Width k n A → Width k n (fun i j => a * A i j)
  | eq {A B} : Width k n A → (∀ i j, i ≤ j → j < n → A i j = B i j) → Width k n B

variable {k n : ℕ} {A : Kernel}
lemma combine (m : ℕ) (F : ℕ → Kernel) (hf : ∀ t, Width k n (F t)) :
    Width k n (fun i j => ∑ t ∈ range m, F t i j) := by
  induction m with
  | zero =>
    exact (Width.atom ∅ (by simp) (fun _ => 0) (by simp)).eq (by intros; simp)
  | succ m ih => exact (ih.add (hf m)).eq (by intros; simp [sum_range_succ])

lemma mix (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (m : ℕ) (F : ℕ → Kernel)
    (hf : ∀ t, Width k n (F t)) : Width k n (fun i j => gap r m (fun t => F t i j)) := by
  induction m generalizing F with
  | zero => exact hf 0
  | succ m ih =>
    exact ((hf 0).scale (1-r) (by linarith)).add
      ((ih (fun h => F (h+1)) (fun h => hf _)).scale r hr)

def row (k c h t i : ℕ) := ∑ x ∈ range k, hit (i + slot c h x) t

lemma row_width (c h t : ℕ) :
    Width k n (fun i j => row k c h t i * row k c h t j) := by
  apply Width.atom ((range k).image (fun x => t - slot c h x))
  · exact card_image_le.trans (by simp)
  intro i hi
  unfold row
  apply sum_eq_zero
  intro x hx
  unfold hit
  rw [if_neg]
  intro e
  exact hi (mem_image.mpr ⟨x, hx, by omega⟩)

-- Translate over all anchors that can hit at least one label.
lemma translate (k n c h i j : ℕ) (ij : i ≤ j) (jn : j < n) :
    (∑ t ∈ range (n+k+h), row k c h t i * row k c h t j) = count k c h (j-i) := by
  unfold row count
  simp_rw [mul_comm (∑ x ∈ range k, hit (i + slot c h x) _), sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun x hx => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun y _ => ?_)
  have ht : j + slot c h x ∈ range (n+k+h) := by
    simp only [mem_range, slot] at *
    split <;> omega
  rw [sum_eq_single_of_mem _ ht (by
    intro t _ ne
    simp [hit, Ne.symm ne])]
  simp only [hit, if_true, one_mul]
  split_ifs <;> first | rfl | omega

def toe (r : ℝ) : Kernel := fun i j => r^(j-i)

theorem endpoint (hk : 2 ≤ k) (r : ℝ) (he : r*((k:ℝ)+1) = k-1) :
    Width k n (toe r) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have rp : 0 ≤ r := by nlinarith
  have ru : r ≤ 1 := by nlinarith
  have p : 0 < (k:ℝ) * ((k:ℝ)-1) := by nlinarith
  have g : Width k n (fun i j => gap r n (fun h =>
      ∑ c ∈ range (k-1), count k c h (j-i))) := by
    apply mix r rp ru n (fun h i j => ∑ c ∈ range (k-1), count k c h (j-i))
    intro h
    apply combine (k-1) (fun c i j => count k c h (j-i))
    intro c
    exact (combine (n+k+h) (fun t i j => row k c h t i * row k c h t j)
      (fun t => row_width c h t)).eq (translate k n c h)
  refine (g.scale ((k:ℝ) * ((k:ℝ)-1))⁻¹ (by positivity)).eq ?_
  intro i j ij jn
  rw [pattern_law k n _ r he (by omega), ← mul_assoc, inv_mul_cancel₀ p.ne', one_mul]
  rfl

lemma mask (ha : Width k n A) (u : ℕ → ℝ) :
    Width k n (fun i j => u i * u j * A i j) := by
  induction ha with
  | atom s hs v hv =>
    exact (Width.atom s hs (fun i => u i * v i) (by
      intro i hi; simp [hv i hi])).eq (by intros; ring)
  | add _ _ ia ib => exact (ia.add ib).eq (by intros; ring)
  | scale a hp _ ia => exact (ia.scale a hp).eq (by intros; ring)
  | eq _ he ia => exact ia.eq (by intro i j ij jn; rw [he i j ij jn])

lemma thin (ha : Width k n A) (q : ℝ) (hp : 0 ≤ q) (hu : q ≤ 1) (m : ℕ) :
    Width k n (fun i j => q^(min j m - min i m) * A i j) := by
  induction m with
  | zero => exact ha.eq (by intros; simp)
  | succ m ih =>
    have l := mask ih (fun i => if i ≤ m then 1 else 0)
    have r := mask ih (fun i => if i ≤ m then 0 else 1)
    refine ((ih.scale q hp).add ((l.add r).scale (1-q) (by linarith))).eq ?_
    intro i j ij _
    by_cases y : j ≤ m
    · simp [y, ij.trans y, y.trans (Nat.le_succ m),
        (ij.trans y).trans (Nat.le_succ m)]
      ring
    by_cases x : i ≤ m
    · have e : min j (m+1) - min i (m+1) = (min j m - min i m) + 1 := by omega
      rw [e, pow_succ]
      simp [y,x]
      ring
    · have e : min j (m+1) - min i (m+1) = min j m - min i m := by omega
      rw [e]
      simp [y,x]
      ring

lemma orthogonal (hk : 1 ≤ k) : Width k n (toe 0) := by
  have point (t : ℕ) : Width k n (fun i j => hit i t * hit j t) :=
    Width.atom {t} (by simpa) (fun i => hit i t) (by
      intro i hi; simp [hit, show i ≠ t by simpa using hi])
  refine (combine n (fun t i j => hit i t * hit j t) point).eq ?_
  intro i j ij jn
  rw [sum_eq_single_of_mem j (mem_range.mpr jn) (by
    intro t _ ht; simp [hit, Ne.symm ht])]
  by_cases h : i = j
  · simp [toe,hit,h]
  · simp [toe,hit,h,zero_pow (show j-i ≠ 0 by omega)]

theorem sufficient (hk : 1 ≤ k) (r : ℝ) (hr : 0 ≤ r) (h : r*((k:ℝ)+1) ≤ k-1) :
    Width k n (toe r) := by
  by_cases one : k = 1
  · subst k
    have : r = 0 := by simp at h; linarith
    rw [this]
    exact orthogonal hk
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  let b := ((k:ℝ)-1)/(k+1)
  have bp : 0 < b := div_pos (by linarith) (by positivity)
  have e : b*((k:ℝ)+1) = k-1 := div_mul_cancel₀ _ (by positivity)
  have u : r/b ≤ 1 := (div_le_one bp).mpr ((le_div_iff₀ (by positivity : (0:ℝ)<k+1)).mpr h)
  refine (thin (endpoint (n:=n) (show 2 ≤ k by omega) b e) (r/b) (by positivity) u n).eq ?_
  intro i j ij jn
  unfold toe
  rw [min_eq_left jn.le, min_eq_left (ij.trans jn.le), ← mul_pow, div_mul_cancel₀ _ bp.ne']
end Change
