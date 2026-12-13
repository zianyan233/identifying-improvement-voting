import Transport
import Mathlib.Tactic.NormNum

/-!
# The integer threshold for the proportional-tail regime

Prefix C j for j positive is n^2 - a (n-j)(n-j+1).  The multiplier is
a=n*c/2 in terms of the unscaled tail coefficient c.  With n=m-1, w=t-1,
the final inequality n ≤ 4*w+2 is m ≤ 4*t-1.
-/
noncomputable section
namespace Improvement.Band

def prescribed (n : ℕ) (a : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else (n:ℝ)*n - a*((n:ℝ)-j)*((n:ℝ)-j+1)

def Exceptional (n w : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ A, Plan n w (prescribed n a) A

theorem scale_le {n w : ℕ} (hn : 2 ≤ n) {a : ℝ} (h : Capacity n w (prescribed n a)) :
    a ≤ 1 := by
  have hl := (h 1 (by omega)).1
  simp only [axis,prescribed,Nat.cast_one,one_ne_zero,if_false] at hl
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ)*((n:ℝ)-1) := mul_pos (by linarith) (by linarith)
  by_contra ha
  have hx := mul_pos (sub_pos.mpr (lt_of_not_ge ha)) hn0
  linarith only [hl,hx]

theorem required {n w : ℕ} (hn : 2 ≤ n) (h : Exceptional n w) : n ≤ 4*w+2 := by
  obtain ⟨a,_,A,hA⟩ := h
  have hc := limits hA
  have ha := scale_le hn hc
  by_contra bad
  let j := n - (2*w+1)
  have hj : 0 < j := by unfold j; omega
  have hjn : j ≤ n := Nat.sub_le _ _
  have he : n = j + (2*w+1) := by unfold j; omega
  have heR : (n:ℝ) = (j:ℝ) + (2*(w:ℝ)+1) := by exact_mod_cast he
  have hb : (4:ℝ)*w+2 < n := by exact_mod_cast lt_of_not_ge bad
  have hw : (0:ℝ) ≤ w := Nat.cast_nonneg _
  have hu := (hc j hjn).2
  simp only [prescribed,hj.ne',if_false,axis,Nat.cast_add] at hu
  have k : (n:ℝ) - j = 2*(w:ℝ)+1 := by linarith only [heR]
  rw [k] at hu
  have hs := mul_nonneg (sub_nonneg.mpr ha)
    (mul_nonneg (show (0:ℝ) ≤ 2*w+1 by linarith) (show (0:ℝ) ≤ 2*w+1+1 by linarith))
  have hx := mul_pos (sub_pos.mpr hb) (show (0:ℝ) < w+1 by linarith)
  have hz : (n:ℝ)*n = (n:ℝ)*((j:ℝ)+(2*(w:ℝ)+1)) :=
    congrArg (fun z : ℝ => (n:ℝ)*z) heR
  linarith only [hu,hs,hx,hz]

theorem consecutive (n j w : ℕ) :
    (0:ℝ) ≤ ((n:ℝ)-j-2*w)*((n:ℝ)-j-2*w-1) := by
  by_cases h : n ≤ j + 2*w
  · have hr : (n:ℝ) ≤ j + 2*(w:ℝ) := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hr : (j:ℝ)+2*w+1 ≤ n := by
      exact_mod_cast (show j+2*w+1 ≤ n by omega)
    exact mul_nonneg (by linarith) (by linarith)

theorem valid {n w : ℕ} (h : n ≤ 4*w+2) : Capacity n w (prescribed n 1) := by
  intro j hj
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hw0 : (0:ℝ) ≤ w := Nat.cast_nonneg _
  by_cases hz : j = 0
  · subst j
    simp only [axis,prescribed,if_true,Nat.cast_zero,mul_zero,zero_add]
    exact ⟨le_rfl,mul_nonneg hn0 hw0⟩
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hnj : (j:ℝ) ≤ n := by exact_mod_cast hj
  have hcap : (n:ℝ) ≤ 4*w+2 := by exact_mod_cast h
  simp only [prescribed,hz,if_false,axis,Nat.cast_add]
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr hnj) (sub_nonneg.mpr hj1)]
  · rcases le_total ((n:ℝ)-j) (w:ℝ) with hs|hs
    · have hx := mul_nonneg (sub_nonneg.mpr hnj)
        (show (0:ℝ) ≤ (n:ℝ)-j+1 by linarith)
      have hy := mul_nonneg hn0 (sub_nonneg.mpr hs)
      linarith only [hx,hy]
    · have hx := mul_nonneg (sub_nonneg.mpr hcap) (sub_nonneg.mpr hs)
      linarith only [consecutive n j w,hx]

theorem allowed {n w : ℕ} (hn : 2 ≤ n) (h : n ≤ 4*w+2) : Exceptional n w := by
  have hv := valid h
  have hz : prescribed n 1 0 = 0 := if_pos rfl
  have he : prescribed n 1 n = axis n n := by
    have hx : n ≠ 0 := by omega
    simp [prescribed,hx,axis]
  have hm : ∀ j < n, prescribed n 1 j ≤ prescribed n 1 (j+1) := by
    intro j hj
    by_cases hj0 : j = 0
    · rw [hj0,hz]
      exact (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans ((hv _ (by omega)).1)
    have hj1 : j+1 ≠ 0 := Nat.succ_ne_zero _
    have hjn : (j:ℝ) < n := by exact_mod_cast hj
    simp only [prescribed,hj0,hj1,if_false,Nat.cast_add,Nat.cast_one]
    linarith only [hjn]
  have hb : ∀ j ≤ n, prescribed n 1 j ≤ axis n n := by
    intro j hj
    by_cases hj0 : j = 0
    · rw [hj0,hz]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hjn : (j:ℝ) ≤ n := by exact_mod_cast hj
    simp only [prescribed,hj0,if_false,axis]
    have hx := mul_nonneg (sub_nonneg.mpr hjn) (show (0:ℝ) ≤ (n:ℝ)-j+1 by linarith)
    linarith only [hx]
  exact ⟨1,zero_lt_one,_,realize hz he hm hb hv⟩

theorem threshold {n w : ℕ} (hn : 2 ≤ n) : Exceptional n w ↔ n ≤ 4*w+2 :=
  ⟨required hn,allowed hn⟩

end Improvement.Band
