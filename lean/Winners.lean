import Positional

/-!
# From indistinguishable rank tilts to strict winners

A tilted score leader is unique, and a tilted Borda leader is a strict
pairwise winner.  Conversely, common Borda scores rule out at least one
candidate as a strict pairwise winner on any one observation fiber.
-/
noncomputable section
namespace Improvement
open Finset
variable {V : Type*} [Fintype V] [LinearOrder V]

theorem contest (w : Weight V) {a b : V} (h : b ≠ a) :
    obs w ahead b a + obs w ahead a b = mass w := by
  simp only [obs,total,item,mass]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rcases (σ.injective.ne h).lt_or_gt with lt|gt
  · simp [ahead,lt,not_lt.mpr lt.le]
  · simp [ahead,gt,not_lt.mpr gt.le]

theorem flat_score (r : ℝ) (s : V → ℝ) (a b : V) :
    score (fun _ => r) s a = score (fun _ => r) s b := by
  simpa only [score,total,rank,Equiv.trans_apply,Equiv.swap_apply_left] using
    reindex (Equiv.swap b a) (fun σ => r * s (σ b))

theorem flat_pair (r : ℝ) (a b : V) :
    obs (fun _ => r) ahead a b = obs (fun _ => r) ahead b a := by
  simpa only [obs,total,item,Equiv.trans_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_right] using
    reindex (Equiv.swap b a) (fun σ => r * ahead (σ b) (σ a))

def budget {I : Type*} [Fintype I] (f : I → ℝ) : ℝ := 1 + ∑ i, |f i|

theorem reserve {I : Type*} [Fintype I] (f : I → ℝ) (i : I) : 0 < budget f + f i := by
  have hm : |f i| ≤ ∑ x, |f x| :=
    single_le_sum (f := fun x => |f x|) (fun x _ => abs_nonneg _) (mem_univ i)
  unfold budget
  linarith only [hm,neg_le_abs (f i)]

theorem tilt_fiber (K : Kernel V) {z : V → ℝ} (h : Invisible K z)
    {T : Weight V → V → Prop} (hs : Stable T)
    (hwin : ∀ a, T ((fun _ => budget z) + rank z a) a) : Fiber K T univ := by
  apply fiber_of_raw K hs _ (fun _ => budget z)
  intro a _
  refine ⟨(fun _ => budget z) + rank z a,fun σ => reserve z (σ a),?_,hwin a⟩
  funext b c
  have h0 := tilt_null K h a b c
  simp only [obs] at h0
  simp only [obs,total_plus,h0,add_zero]

theorem positional_impossibility (K : Kernel V) {s : V → ℝ}
    (hl : s K.last = 0) (hn : ¬ Visible K s) : Fiber K (lead s) univ := by
  obtain ⟨z,hz,h⟩ := invisible_direction K hl hn
  apply tilt_fiber K hz (lead_stable s)
  intro a b hb
  simp only [score,total_plus]
  have hf := flat_score (budget z) s b a
  have h1 := competitor_neg z s hz.2.1 h a b hb
  have h2 := favorite_pos z s h a
  simp only [score] at hf h1 h2
  linarith only [hf,h1,h2]

theorem condorcet_impossibility (K : Kernel V)
    (hn : ¬ Visible K borda) : Fiber K wins univ := by
  have hl : borda K.last = 0 := by
    exact sum_eq_zero fun i _ => if_neg (not_lt.mpr (K.greatest i))
  obtain ⟨z,hz,h⟩ := invisible_direction K hl hn
  apply tilt_fiber K hz wins_stable
  intro a b hb
  have h1 : 0 < obs (rank z a) ahead b a := by
    have h2 := favorite_pos z borda h a
    rw [← pair_borda] at h2
    by_contra hh
    apply (not_le_of_gt h2)
    refine sum_nonpos fun u _ => ?_
    by_cases e : u = a
    · simp [e,obs,total,item,ahead]
    have he := tilt_obs z ahead a b a (Equiv.swap b u)
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (Ne.symm hb) (Ne.symm e)] at he
    rw [he]
    exact le_of_not_gt hh
  have h2 := contest (rank z a) hb
  rw [tilt_mass z hz.2.1] at h2
  have hf := flat_pair (budget z) a b
  simp only [obs,total_plus] at h1 h2 hf ⊢
  linarith only [hf,h1,h2]

def net (w : Weight V) (a : V) : ℝ :=
  ∑ b, (obs w ahead b a - obs w ahead a b)

theorem net_pos (K : Kernel V) {w : Weight V} {a : V} (h : wins w a) : 0 < net w a := by
  have ex : ∃ b : V, b ≠ a := by
    by_cases e : K.first = a
    · exact ⟨K.last,fun h1 => K.lt.ne' (h1.trans e.symm)⟩
    · exact ⟨K.first,e⟩
  obtain ⟨b,hb⟩ := ex
  unfold net
  refine sum_pos' ?_ ⟨b,mem_univ _,sub_pos.mpr (h b hb)⟩
  intro x _
  by_cases hx : x = a
  · rw [hx,sub_self]
  · exact (sub_pos.mpr (h x hx)).le

theorem net_formula (w : Weight V) (a : V) : net w a =
    2 * score w borda a - ∑ b : V, if b = a then 0 else mass w := by
  rw [← pair_borda, Finset.mul_sum,← sum_sub_distrib]
  unfold net
  refine sum_congr rfl fun b _ => ?_
  by_cases h : b = a
  · simp [h,obs,total,item,ahead]
  · rw [if_neg h]
    linarith only [contest w h]

/-- For every observed table from one population, an excluded candidate
can be chosen from that table's fiber, with no access to the true profile. -/
theorem exclude_one (K : Kernel V) (hv : Visible K borda) (w : Weight V) :
    ∃ a, ∀ u : Weight V, obs u K.p = obs w K.p → ¬ wins u a := by
  have hz : ∑ a, net w a = 0 := by
    simp only [net,sum_sub_distrib]
    exact sub_eq_zero.mpr sum_comm
  have ex : ∃ a, net w a ≤ 0 := by
    by_contra hh
    have hp := sum_pos (s := univ) (f := net w)
      (fun i _ => lt_of_not_ge fun he => hh ⟨i,he⟩) ⟨K.first,mem_univ _⟩
    exact hp.ne' hz
  obtain ⟨a,ha⟩ := ex
  refine ⟨a,?_⟩
  intro u e h
  have hp := net_pos K h
  rw [net_formula,recover K hv e,same_mass K e,← net_formula] at hp
  exact (not_lt_of_ge ha) hp

end Improvement
