import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transportation between two ordered interval partitions

Write n=m-1, w=t-1. Rows start at 0 (queried rank 2), columns at 0
(returned rank 1). Multiply all row and column masses by n to keep the
canonical construction integral. Positivity within the band is not required.
-/
noncomputable section
namespace Improvement.Band
open Finset

def axis (n i : ℕ) : ℝ := (n : ℝ)*i
def segment (a b x : ℝ) : ℝ := min b x - min a x
def fill (n : ℕ) (C : ℕ → ℝ) (r q : ℕ) : ℝ :=
  segment (axis n r) (axis n (r+1)) (C (q+1)) -
  segment (axis n r) (axis n (r+1)) (C q)

structure Plan (n w : ℕ) (C : ℕ → ℝ) (A : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ r < n, ∀ q < n, 0 ≤ A r q
  band : ∀ r < n, ∀ q < n, r < q ∨ q + w < r → A r q = 0
  rows : ∀ r < n, (∑ q ∈ range n, A r q) = (n : ℝ)
  columns : ∀ j ≤ n, (∑ r ∈ range n, ∑ q ∈ range j, A r q) = C j

def Capacity (n w : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ j ≤ n, axis n j ≤ C j ∧ C j ≤ axis n (j+w)

theorem axis_mono (n : ℕ) {j k : ℕ} (h : j ≤ k) : axis n j ≤ axis n k :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (Nat.cast_nonneg n)

theorem limits {n w : ℕ} {C : ℕ → ℝ} {A : ℕ → ℕ → ℝ} (p : Plan n w C A) :
    Capacity n w C := by
  intro j hj
  constructor
  · calc
      axis n j = ∑ _ ∈ range j, (n : ℝ) := by
        simp [axis,nsmul_eq_mul,mul_comm]
      _ = ∑ r ∈ range j, ∑ q ∈ range j, A r q := by
        refine sum_congr rfl fun r hr => ?_
        have h := mem_range.mp hr
        rw [← p.rows r (h.trans_le hj)]
        symm
        refine sum_subset (range_mono hj) ?_
        intro q hq hne
        rw [mem_range] at hne
        exact p.band r (h.trans_le hj) q (mem_range.mp hq) (.inl (by omega))
      _ ≤ ∑ r ∈ range n, ∑ q ∈ range j, A r q :=
        sum_le_sum_of_subset_of_nonneg (range_mono hj) fun r hr _ =>
          sum_nonneg fun q hq => p.nonneg r (mem_range.mp hr) q ((mem_range.mp hq).trans_le hj)
      _ = C j := p.columns _ hj
  · let u := min n (j+w)
    have hun : u ≤ n := min_le_left _ _
    calc
      C j = ∑ r ∈ range u, ∑ q ∈ range j, A r q := by
        rw [← p.columns j hj]
        symm
        refine sum_subset (range_mono hun) ?_
        intro r hr hne
        have hrn := mem_range.mp hr
        rw [mem_range] at hne
        have hrj : j+w ≤ r := by unfold u at hne; omega
        refine sum_eq_zero fun q hq => ?_
        have hqj := mem_range.mp hq
        exact p.band r hrn q (hqj.trans_le hj) (.inr (by omega))
      _ ≤ ∑ _ ∈ range u, (n : ℝ) := by
        refine sum_le_sum fun r hr => ?_
        have hrn := (mem_range.mp hr).trans_le hun
        rw [← p.rows r hrn]
        exact sum_le_sum_of_subset_of_nonneg (range_mono hj) fun q hq _ =>
          p.nonneg r hrn q (mem_range.mp hq)
      _ = axis n u := by simp [axis,nsmul_eq_mul,mul_comm]
      _ ≤ axis n (j+w) := axis_mono _ (min_le_right _ _)

theorem segment_zero {a b x : ℝ} (h : a ≤ b) (hx : x ≤ a) : segment a b x = 0 := by
  rw [segment,min_eq_right (hx.trans h),min_eq_right hx,sub_self]

theorem segment_full {a b x : ℝ} (h : a ≤ b) (hx : b ≤ x) :
    segment a b x = b-a := by
  rw [segment,min_eq_left hx,min_eq_left (h.trans hx)]

theorem segment_mono {a b x y : ℝ} (h : a ≤ b) (e : x ≤ y) :
    segment a b x ≤ segment a b y := by
  rcases le_total x a with hx|hx
  · rw [segment_zero h hx]
    exact sub_nonneg.mpr (min_le_min_right _ h)
  · rw [segment,segment,min_eq_left hx,min_eq_left (hx.trans e)]
    exact sub_le_sub (min_le_min_left _ e) le_rfl

theorem telescope (n : ℕ) (C : ℕ → ℝ) (hz : C 0 = 0) (r j : ℕ) :
    ∑ q ∈ range j, fill n C r q = segment (axis n r) (axis n (r+1)) (C j) := by
  unfold fill
  rw [sum_range_sub (fun q => segment (axis n r) (axis n (r+1)) (C q)),hz,
    segment_zero (axis_mono n (Nat.le_succ r))
      (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg r)),sub_zero]

theorem realize {n w : ℕ} {C : ℕ → ℝ} (hz : C 0 = 0) (he : C n = axis n n)
    (hm : ∀ i < n, C i ≤ C (i+1)) (hb : ∀ j ≤ n, C j ≤ axis n n)
    (h : Capacity n w C) : Plan n w C (fill n C) := by
  constructor
  · intro r _ q hq
    exact sub_nonneg.mpr (segment_mono (axis_mono n (Nat.le_succ r)) (hm q hq))
  · intro r _ q hq hor
    have hra := axis_mono n (Nat.le_succ r)
    rcases hor with h1|h2
    · have hx := (axis_mono n (show r+1 ≤ q from h1)).trans (h q hq.le).1
      rw [fill,segment_full hra (hx.trans (hm q hq)),segment_full hra hx,sub_self]
    · have hx := (h (q+1) hq).2.trans (axis_mono n (show q+1+w ≤ r by omega))
      rw [fill,segment_zero hra hx,segment_zero hra ((hm q hq).trans hx),sub_self]
  · intro r hr
    rw [telescope _ _ hz,he,segment_full (axis_mono n (Nat.le_succ r)) (axis_mono n hr)]
    simp [axis,mul_add]
  · intro j hj
    have hp := (axis_mono n (Nat.zero_le j)).trans (h j hj).1
    simp only [telescope n C hz,segment]
    rw [sum_range_sub (fun r => min (axis n r) (C j)),min_eq_right (hb j hj),
      min_eq_left hp]
    simp [axis]

end Improvement.Band
