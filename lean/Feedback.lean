import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exact observation experiment

Candidates and ranks use the same finite type. A ballot is the bijection
taking each candidate to its rank, with smaller ranks preferred. We allow
signed populations in intermediate calculations. Indistinguishability
certificates themselves use probability distributions on complete ballots.
-/
noncomputable section
namespace Improvement
open Finset

abbrev Ballot (V : Type*) := Equiv.Perm V
abbrev Weight (V : Type*) := Ballot V → ℝ
abbrev Table (V : Type*) := V → V → ℝ

variable {V : Type*} [Fintype V] [LinearOrder V]

structure Kernel (V : Type*) [Fintype V] [LinearOrder V] where
  first : V
  last : V
  lt : first < last
  least : ∀ i, first ≤ i
  greatest : ∀ i, i ≤ last
  p : Table V
  nonneg : ∀ i j, 0 ≤ p i j
  above : ∀ i j, i < j → p i j = 0
  diag : ∀ i, p i i = if i = first then 1 else 0
  row : ∀ i, ∑ j, p i j = 1

def Kernel.col (K : Kernel V) (i : V) : ℝ := (∑ j, K.p j i) - K.p i i

def mass (w : Weight V) : ℝ := ∑ σ, w σ
def prob (w : Weight V) : Prop := mass w = 1 ∧ ∀ σ, 0 ≤ w σ
def scale (r : ℝ) (w : Weight V) : Weight V := fun σ => r*w σ
def total (w X : Weight V) : ℝ := ∑ σ, w σ * X σ
def rank (f : V → ℝ) (a : V) : Weight V := fun σ => f (σ a)
def item (p : Table V) (u v : V) : Weight V := fun σ => p (σ u) (σ v)
def ahead (i j : V) : ℝ := if j < i then 1 else 0
def borda (i : V) : ℝ := ∑ j, ahead j i
def obs (w : Weight V) (p : Table V) : Table V := fun u v => total w (item p u v)
def score (w : Weight V) (s : V → ℝ) (a : V) : ℝ := total w (rank s a)
def lead (s : V → ℝ) (w : Weight V) (a : V) : Prop :=
  ∀ b, b ≠ a → score w s b < score w s a
def wins (w : Weight V) (a : V) : Prop :=
  ∀ b, b ≠ a → obs w ahead a b < obs w ahead b a

@[simp] theorem total_plus (x y X : Weight V) :
    total (x+y) X = total x X + total y X := by
  simp [total,add_mul,sum_add_distrib]

@[simp] theorem total_minus (x y X : Weight V) :
    total (x-y) X = total x X - total y X := by
  simp [total,sub_mul,sum_sub_distrib]

@[simp] theorem total_scale (r : ℝ) (x X : Weight V) :
    total (scale r x) X = r * total x X := by
  simp [total,scale,Finset.mul_sum,mul_assoc]

@[simp] theorem mass_scale (r : ℝ) (w : Weight V) :
    mass (scale r w) = r * mass w := by
  simp [mass,scale,Finset.mul_sum]

@[simp] theorem total_unit (w : Weight V) : total w (fun _ => 1) = mass w := by
  simp [total,mass]

theorem incoming (w : Weight V) (p : Table V) (a : V) :
    (∑ b, obs w p b a) = score w (fun i => ∑ j, p j i) a := by
  simp only [obs,total,item,score,rank]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum,Equiv.sum_comp σ (fun j => p j (σ a))]

theorem outgoing (w : Weight V) (p : Table V) (a : V) :
    (∑ b, obs w p a b) = score w (fun i => ∑ j, p i j) a := by
  simp only [obs,total,item,score,rank]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum,Equiv.sum_comp σ (fun j => p (σ a) j)]

theorem conserved (K : Kernel V) (w : Weight V) (a : V) :
    ∑ b, obs w K.p a b = mass w := by
  rw [outgoing]
  simp only [score,K.row]
  exact total_unit w

theorem same_mass (K : Kernel V) {u v : Weight V}
    (h : obs u K.p = obs v K.p) : mass u = mass v := by
  rw [← conserved K u K.first,← conserved K v K.first,h]

def Visible (K : Kernel V) (s : V → ℝ) : Prop :=
  ∃ c : ℝ, ∀ i, i ≠ K.first → s i = c * K.col i

theorem recover_formula (K : Kernel V) (s : V → ℝ) {c : ℝ}
    (h : ∀ i, i ≠ K.first → s i = c * K.col i) (w : Weight V) (a : V) :
    score w s a = (s K.first - c*K.col K.first - c) * obs w K.p a a +
      c * ∑ b, obs w K.p b a := by
  rw [incoming]
  simp only [score,obs,total,rank,item]
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro σ _
  have key : s (σ a) =
      (s K.first - c*K.col K.first - c) * K.p (σ a) (σ a) +
      c * ∑ j, K.p j (σ a) := by
    by_cases hx : σ a = K.first
    · rw [hx]
      simp only [Kernel.col,K.diag,if_true]
      ring
    · rw [h _ hx,Kernel.col,K.diag,if_neg hx]
      ring
  rw [key]
  ring

theorem recover (K : Kernel V) {s : V → ℝ} (h : Visible K s) {u v : Weight V}
    (e : obs u K.p = obs v K.p) (a : V) : score u s a = score v s a := by
  obtain ⟨_,hc⟩ := h
  rw [recover_formula K s hc u,recover_formula K s hc v,e]

/-- Rank points over opponents are exactly the expected Borda score. -/
theorem pair_borda (w : Weight V) (a : V) :
    (∑ b, obs w ahead b a) = score w borda a :=
  incoming w ahead a

/-- Relabeling candidates leaves summation over all full ballots unchanged. -/
theorem reindex (e : Ballot V) (F : Weight V) :
    (∑ σ : Ballot V, F (e.trans σ)) = ∑ σ, F σ := by
  exact Equiv.sum_comp (e.symm.equivCongr (Equiv.refl V)) F

def Stable (T : Weight V → V → Prop) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ w a, T w a → T (scale r w) a

theorem lead_stable (s : V → ℝ) : Stable (lead s) := by
  intro r hr w a h b hb
  simp only [score,total_scale]
  exact mul_lt_mul_of_pos_left (h b hb) hr

theorem wins_stable : Stable (wins (V := V)) := by
  intro r hr w a h b hb
  simp only [obs,total_scale]
  exact mul_lt_mul_of_pos_left (h b hb) hr

/-- Every specified candidate is a strict winner on some probability profile
inducing one common table. -/
def Fiber (K : Kernel V) (T : Weight V → V → Prop) (S : Finset V) : Prop :=
  ∃ q : Table V, ∀ a ∈ S, ∃ w : Weight V, prob w ∧ obs w K.p = q ∧ T w a

theorem fiber_of_raw (K : Kernel V) {T : Weight V → V → Prop} (hs : Stable T)
    (S : Finset V) (base : Weight V)
    (cert : ∀ a ∈ S, ∃ w : Weight V, (∀ σ, 0 < w σ) ∧
      obs w K.p = obs base K.p ∧ T w a) : Fiber K T S := by
  refine ⟨fun i j => (mass base)⁻¹ * obs base K.p i j,?_⟩
  intro a ha
  obtain ⟨w,hw,he,ht⟩ := cert a ha
  have hm := same_mass K he
  have hpos : 0 < mass base := by
    rw [← hm]
    exact Finset.sum_pos (fun i _ => hw i) ⟨Equiv.refl V,mem_univ _⟩
  have hi := inv_pos.mpr hpos
  refine ⟨scale (mass base)⁻¹ w,⟨?_,fun σ => (mul_pos hi (hw σ)).le⟩,?_,hs _ hi _ _ ht⟩
  · rw [mass_scale,hm,inv_mul_cancel₀ hpos.ne']
  · funext i j
    rw [← he]
    exact total_scale _ _ _

/-- Any randomized response rule assigning probabilities to candidates has
success times the size of the certified fiber at most one on some input. -/
theorem pigeonhole {K : Kernel V} {T : Weight V → V → Prop} {S : Finset V}
    (hf : Fiber K T S) (hS : S.Nonempty) (R : Table V → V → ℝ)
    (hn : ∀ q a, 0 ≤ R q a) (ht : ∀ q, ∑ a, R q a = 1) :
    ∃ w a, prob w ∧ a ∈ S ∧ T w a ∧ (S.card : ℝ)*R (obs w K.p) a ≤ 1 := by
  obtain ⟨q,hq⟩ := hf
  by_contra bad
  have hh : ∀ a ∈ S, 1 < (S.card : ℝ)*R q a := by
    intro a ha
    obtain ⟨w,hw,e,h⟩ := hq a ha
    exact lt_of_not_ge fun hle => bad ⟨w,a,hw,ha,h,by rw [e]; exact hle⟩
  have hsum := Finset.sum_lt_sum_of_nonempty hS hh
  have hle : (∑ a ∈ S, R q a) ≤ 1 := by
    rw [← ht q]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun a _ _ => hn q a)
  rw [← Finset.mul_sum,sum_const,nsmul_eq_mul,mul_one] at hsum
  exact (not_lt_of_ge (mul_le_of_le_one_right (Nat.cast_nonneg S.card) hle)) hsum

end Improvement
