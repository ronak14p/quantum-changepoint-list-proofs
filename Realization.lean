import Window
import Mathlib.Analysis.Real.Sqrt
open Finset
noncomputable section
namespace Change

-- Finite outcome amplitudes. Columns i are indexed by labels, rows o by outcomes.
-- Completeness on their span is exactly preservation of the Gram matrix.
def Realizes (k n : ℕ) (A : Kernel) : Prop :=
  ∃ (m : ℕ) (v : ℕ → ℕ → ℝ) (L : ℕ → Finset ℕ),
    (∀ o < m, (L o).card ≤ k ∧ ∀ i, i ∉ L o → v o i = 0) ∧
    ∀ i j, i ≤ j → j < n → ∑ o ∈ range m, v o i * v o j = A i j

variable {k n : ℕ} {A : Kernel}
theorem extract (h : Width k n A) : Realizes k n A := by
  induction h with
  | atom s hs v hv =>
    exact ⟨1, fun _ => v, fun _ => s, fun _ _ => ⟨hs,hv⟩, by intros; simp⟩
  | @add A B _ _ ha hb =>
    obtain ⟨a,v,L,sv,gv⟩ := ha
    obtain ⟨b,w,M,sw,gw⟩ := hb
    refine ⟨a+b, fun o => if o < a then v o else w (o-a),
      fun o => if o < a then L o else M (o-a), ?_, ?_⟩
    · intro o ho
      by_cases e : o < a
      · simpa [e] using sv o e
      · simpa [e] using sw (o-a) (by omega)
    intro i j ij jn
    dsimp only
    rw [sum_range_add, ← gv i j ij jn, ← gw i j ij jn]
    congr 1
    · exact sum_congr rfl (fun o ho => by simp [mem_range.mp ho])
    · exact sum_congr rfl (fun o _ => by simp)
  | scale a hp _ ih =>
    obtain ⟨m,v,L,sv,gv⟩ := ih
    refine ⟨m, fun o i => Real.sqrt a * v o i, L, ?_, ?_⟩
    · intro o ho
      exact ⟨(sv o ho).1, fun i hi => by simp [(sv o ho).2 i hi]⟩
    intro i j ij jn
    dsimp only
    rw [← gv i j ij jn, mul_sum]
    refine sum_congr rfl (fun o _ => ?_)
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hp]
  | eq _ e ih =>
    obtain ⟨m,v,L,sv,gv⟩ := ih
    exact ⟨m,v,L,sv,fun i j ij jn => (gv i j ij jn).trans (e i j ij jn)⟩

theorem recover (h : Realizes k n A) : Width k n A := by
  obtain ⟨m,v,L,sv,gv⟩ := h
  have z : ∀ t, Width k n (fun i j => if t < m then v t i * v t j else 0) := by
    intro t
    by_cases e : t < m
    · simp only [if_pos e]
      exact Width.atom (L t) (sv t e).1 (v t) (sv t e).2
    · simp only [if_neg e]
      exact (Width.atom ∅ (by simp) (fun _ => 0) (by simp)).eq (by intros; simp)
  refine (combine m _ z).eq ?_
  intro i j ij jn
  rw [← gv i j ij jn]
  exact sum_congr rfl (fun o ho => if_pos (mem_range.mp ho))

theorem all_lengths {r : ℝ} (hk : 1 ≤ k) (hr : 0 ≤ r) (hu : r ≤ 1) :
    (∀ n : ℕ, Realizes k n (toe r)) ↔ r*((k:ℝ)+1) ≤ k-1 := by
  rw [← sharp hk hr hu]
  exact ⟨fun h n => recover (h n), fun h n => extract (h n)⟩

-- Explicit boundary statements, including the conventions for powers at 0.
theorem one {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    (∀ n, Realizes 1 n (toe r)) ↔ r = 0 := by
  rw [all_lengths le_rfl hr hu]
  simp
  constructor <;> intro h <;> linarith

theorem zero (n : ℕ) : Realizes 1 n (toe 0) := extract (orthogonal le_rfl)

-- Real-part data of product-refined positive effects. Their diagonal response
-- factorizes site by site, and each pair satisfies the PSD minor inequality.
structure ProductTests (k : ℕ) (r : ℝ) (s : Finset ℕ)
    (E : ℕ → Word k → Word k → ℝ) : Prop where
  pos : ∀ o ∈ s, ∀ x, 0 ≤ E o x x
  norm : ∀ x, ∑ o ∈ s, E o x x = 1
  edge : (∑ o ∈ s, E o (fun _ => false) (fun _ => true)) = r^k
  minor : ∀ o ∈ s, ∀ x y, (E o x y)^2 ≤ E o x x * E o y y
  factor : ∀ o ∈ s, ∃ p : Fin k → Bool → ℝ, ∀ x, E o x x = ∏ j, p j (x j)

theorem product_tests {r : ℝ} {s : Finset ℕ} {E : ℕ → Word k → Word k → ℝ}
    (h : ProductTests k r s E) : Tests k r s E := by
  refine ⟨h.pos,h.norm,h.edge,?_⟩
  intro o ho i _ x y t
  let a := splice i y x
  let b := splice i x y
  have e : E o x x * E o y y = E o a a * E o b b := by
    obtain ⟨p,hp⟩ := h.factor o ho
    simp only [hp, ← prod_mul_distrib]
    refine prod_congr rfl (fun j _ => ?_)
    simp only [a,b,splice]
    split <;> first | rfl | exact mul_comm _ _
  have m := h.minor o ho x y
  rw [e] at m
  change 0 ≤ E o a a - 2*t*E o x y + t^2*E o b b
  rcases (h.pos o ho b).eq_or_lt with z|z
  · rw [← z, mul_zero] at m
    have w : E o x y = 0 := by nlinarith
    simpa [w, ← z] using h.pos o ho a
  · apply nonneg_of_mul_nonneg_left _ z
    nlinarith [sq_nonneg (E o x y - t * E o b b)]
end Change
