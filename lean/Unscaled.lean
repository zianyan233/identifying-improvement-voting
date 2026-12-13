import Bandwidth

/-!
# Unscaled stochastic rows and the original bandwidth threshold

Delete the forced top self-response. With n=m-1 and w=t-1 the admissible
column q for row r satisfies q ≤ r ≤ q+w. The queried position is r+2
and the response position is q+1. Column zero is left unrestricted.
-/
noncomputable section
namespace Improvement.Band
open Finset

structure Stochastic (n w : ℕ) (c : ℝ) (p : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ r < n, ∀ q < n, 0 ≤ p r q
  band : ∀ r < n, ∀ q < n, r < q ∨ q + w < r → p r q = 0
  rows : ∀ r < n, (∑ q ∈ range n, p r q) = 1
  tail : ∀ q < n, 0 < q → (∑ r ∈ range n, p r q) = c*((n:ℝ)-q)

def demand (n : ℕ) (p : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ r ∈ range n, ∑ q ∈ range j, p r q

theorem step_demand (n : ℕ) (p : ℕ → ℕ → ℝ) (q : ℕ) :
    demand n p (q+1) = demand n p q + ∑ r ∈ range n, p r q := by
  simp only [demand,sum_range_succ,sum_add_distrib]

theorem step_prescribed (n : ℕ) (a : ℝ) (q : ℕ) (hq : 0 < q) :
    prescribed n a (q+1) = prescribed n a q + 2*a*((n:ℝ)-q) := by
  simp only [prescribed,hq.ne',Nat.succ_ne_zero,if_false,Nat.cast_add,Nat.cast_one]
  ring

theorem unscale {n w : ℕ} (hn : 2 ≤ n) (he : Exceptional n w) :
    ∃ c : ℝ, 0 < c ∧ ∃ p, Stochastic n w c p := by
  obtain ⟨a,ha,A,hA⟩ := he
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi := inv_pos.mpr hp
  refine ⟨(n:ℝ)⁻¹ * (2*a),mul_pos hi (mul_pos (by linarith) ha),
    fun r q => (n:ℝ)⁻¹ * A r q,?_⟩
  constructor
  · intro r hr q hq
    exact mul_nonneg hi.le (hA.nonneg r hr q hq)
  · intro r hr q hq e
    rw [hA.band r hr q hq e,mul_zero]
  · intro r hr
    rw [← Finset.mul_sum,hA.rows r hr,inv_mul_cancel₀ hp.ne']
  · intro q hq h0
    have hk : demand n A (q+1) = prescribed n a (q+1) := hA.columns _ hq
    have hj : demand n A q = prescribed n a q := hA.columns _ hq.le
    rw [step_demand,hj,step_prescribed n a q h0] at hk
    rw [← Finset.mul_sum,add_left_cancel hk,← mul_assoc (n:ℝ)⁻¹ (2*a)]

theorem rescale {n w : ℕ} (hn : 2 ≤ n)
    (ex : ∃ c : ℝ, 0 < c ∧ ∃ p, Stochastic n w c p) : Exceptional n w := by
  obtain ⟨c,hc,p,hp⟩ := ex
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let a := (n:ℝ)*c/2
  let A := fun r q => (n:ℝ)*p r q
  have hr : ∀ r < n, ∑ q ∈ range n, A r q = (n : ℝ) := by
    intro r h
    unfold A
    rw [← Finset.mul_sum,hp.rows r h,mul_one]
  refine ⟨a,div_pos (mul_pos hn0 hc) (by linarith),A,?_,?_,hr,?_⟩
  · intro r h q hq
    exact mul_nonneg hn0.le (hp.nonneg r h q hq)
  · intro r h q hq e
    unfold A
    rw [hp.band r h q hq e,mul_zero]
  · intro j hj
    change demand n A j = prescribed n a j
    by_cases h0 : j = 0
    · subst j; simp [demand,prescribed]
    refine Nat.decreasingInduction' (P := fun k => demand n A k = prescribed n a k) ?_ hj ?_
    · intro k hk hjk ih
      have hpos : 0 < k := by omega
      have hcol : ∑ r ∈ range n, A r k = 2*a*((n:ℝ)-k) := by
        unfold A a
        rw [← Finset.mul_sum,hp.tail k hk hpos]
        ring
      rw [step_demand,hcol,step_prescribed n a k hpos] at ih
      exact add_right_cancel ih
    · have ht : demand n A n = ∑ _ ∈ range n, (n:ℝ) :=
        sum_congr rfl fun r h => hr r (mem_range.mp h)
      rw [ht]
      have hnn : n ≠ 0 := by omega
      simp [nsmul_eq_mul,prescribed,hnn]

theorem bandwidth_threshold (m t : ℕ) (hm : 3 ≤ m) (ht : 1 ≤ t) :
    (∃ c : ℝ, 0 < c ∧ ∃ p, Stochastic (m-1) (t-1) c p) ↔ m ≤ 4*t-1 := by
  have hn : 2 ≤ m-1 := by omega
  have eq : (∃ c : ℝ, 0 < c ∧ ∃ p, Stochastic (m-1) (t-1) c p) ↔
      Exceptional (m-1) (t-1) := ⟨rescale hn,unscale hn⟩
  rw [eq,threshold hn]
  omega

end Improvement.Band
