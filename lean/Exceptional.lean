import Winners
import Columns

/-!
# The sharp exceptional Condorcet fiber

For a specified winner a and an excluded candidate d, add every cycle
a > b > d > a.  The baseline has full support and additional mass on
ballots placing d last.  Thus a keeps a strict victory against d.
-/
noncomputable section
namespace Improvement
open Finset
variable {V : Type*} [Fintype V] [LinearOrder V]

theorem sum_observations (W : V → Weight V) (p : Table V) (u v : V) :
    obs (fun σ => ∑ i, W i σ) p u v = ∑ i, obs (W i) p u v := by
  simp only [obs,total,Finset.sum_mul]
  exact sum_comm

theorem for_opponent (K : Kernel V) (hg : Gap K) (a d : V) (ha : a ≠ d) (b : V) :
    ∃ w : Weight V, (∀ u v, obs w K.p u v = 0) ∧
    ∀ c : V, c ≠ a → c ≠ d →
      obs w ahead c a = (if b = c then 1 else 0) ∧
      obs w ahead a c = (if b = c then -1 else 0) := by
  by_cases hb : b = a ∨ b = d
  · refine ⟨fun _ => 0,fun u v => by simp [obs,total],?_⟩
    intro c hc hd
    have hne : b ≠ c := by
      rcases hb with rfl|rfl
      · exact hc.symm
      · exact hd.symm
    simp [obs,total,hne]
  have hab : a ≠ b := fun e => hb (.inl e.symm)
  have hbd : b ≠ d := fun e => hb (.inr e)
  obtain ⟨w,hw,he⟩ := cycle_direction K hg ⟨a,b,d,hab,ha,hbd⟩
  refine ⟨w,hw,?_⟩
  intro c hc hd
  rw [he,he]
  by_cases h : b = c
  · subst c
    simp [Names.sign,hab,ha,hbd,hab.symm]
  · simp [Names.sign,h,Ne.symm h,hc,hd,ha,hab]

theorem all_opponents (K : Kernel V) (hg : Gap K) (a d : V) :
    ∃ z : Weight V, (∀ u v, obs z K.p u v = 0) ∧
      (a ≠ d → ∀ b, b ≠ a → b ≠ d → obs z ahead a b < obs z ahead b a) := by
  by_cases ha : a = d
  · exact ⟨fun _ => 0,fun _ _ => by simp [obs,total],fun h => False.elim (h ha)⟩
  let Z := fun b => Classical.choose (for_opponent K hg a d ha b)
  have hZ (b : V) := Classical.choose_spec (for_opponent K hg a d ha b)
  refine ⟨fun σ => ∑ i, Z i σ,?_,?_⟩
  · intro u v
    rw [sum_observations Z]
    exact sum_eq_zero fun i _ => (hZ i).1 u v
  · intro _ b hb hd
    rw [sum_observations Z,sum_observations Z]
    have h1 : (∑ i, obs (Z i) ahead a b) = ∑ i : V, if i = b then (-1:ℝ) else 0 :=
      sum_congr rfl fun i _ => ((hZ i).2 b hb hd).2
    have h2 : (∑ i, obs (Z i) ahead b a) = ∑ i : V, if i = b then (1:ℝ) else 0 :=
      sum_congr rfl fun i _ => ((hZ i).2 b hb hd).1
    rw [h1,h2]
    simp

def bias (K : Kernel V) (d : V) : Weight V := fun σ => if σ d = K.last then 1 else 0

theorem bias_eq (K : Kernel V) {a b d : V} (ha : a ≠ d) (hb : b ≠ d) :
    obs (bias K d) ahead a b = obs (bias K d) ahead b a := by
  simpa only [obs,total,item,bias,Equiv.trans_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hb.symm ha.symm] using
    reindex (Equiv.swap b a) (fun σ => bias K d σ * ahead (σ b) (σ a))

theorem bias_wins (K : Kernel V) {a d : V} (h : a ≠ d) :
    obs (bias K d) ahead a d = 0 ∧ 1 ≤ obs (bias K d) ahead d a := by
  have h0 : obs (bias K d) ahead a d = 0 := by
    refine sum_eq_zero fun σ _ => ?_
    by_cases he : σ d = K.last
    · simp [bias,item,ahead,he,not_lt.mpr (K.greatest (σ a))]
    · simp [bias,he]
  refine ⟨h0,?_⟩
  have hm : 1 ≤ mass (bias K d) := by
    have hp : ∀ σ ∈ (univ : Finset (Ballot V)), 0 ≤ bias K d σ := by
      intro σ _
      unfold bias
      split <;> simp
    have he := single_le_sum (f := bias K d) hp (mem_univ (Equiv.swap d K.last))
    simpa [bias,mass] using he
  have hc := contest (bias K d) h
  linarith only [hc,hm,h0]

def envelope (W : V → Weight V) : ℝ := 1 + 2 * ∑ a, ∑ σ, |W a σ|
def base (K : Kernel V) (d : V) (r : ℝ) : Weight V :=
  (fun _ => r) + scale r (bias K d)

theorem reserved (W : V → Weight V) (a : V) :
    2*(∑ σ, |W a σ|) < envelope W := by
  have h : (∑ σ, |W a σ|) ≤ ∑ b, ∑ σ, |W b σ| :=
    single_le_sum (f := fun b => ∑ σ, |W b σ|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ a)
  unfold envelope
  linarith only [h]

theorem positive_raw (K : Kernel V) (d : V) (w : Weight V) {r : ℝ}
    (hr : 2*(∑ σ, |w σ|) < r) (σ : Ballot V) :
    0 < (base K d r + w) σ := by
  have hh : |w σ| ≤ ∑ τ, |w τ| :=
    single_le_sum (f := fun τ => |w τ|) (fun _ _ => abs_nonneg _) (mem_univ σ)
  change 0 < r + r * (if σ d = K.last then 1 else 0) + w σ
  split <;> linarith only [hr,hh,abs_nonneg (w σ),neg_le_abs (w σ)]

theorem upper_margin (w : Weight V) (a b : V) :
    obs w ahead a b - obs w ahead b a ≤ 2 * ∑ σ, |w σ| := by
  simp only [obs,total,item]
  rw [← sum_sub_distrib,Finset.mul_sum]
  refine sum_le_sum fun σ _ => ?_
  unfold ahead
  split <;> split <;> linarith only [le_abs_self (w σ),neg_le_abs (w σ),abs_nonneg (w σ)]

theorem retain (K : Kernel V) {a d : V} (ha : a ≠ d) (z : Weight V) {r : ℝ}
    (hr : 2*(∑ σ, |z σ|) < r)
    (hp : ∀ b, b ≠ a → b ≠ d → obs z ahead a b < obs z ahead b a) :
    wins (base K d r + z) a := by
  intro b hb
  have hf := flat_pair r a b
  by_cases hd : b = d
  · subst b
    obtain ⟨h0,h1⟩ := bias_wins K ha
    have hpos : (0:ℝ) < r :=
      lt_of_le_of_lt (mul_nonneg (by linarith) (sum_nonneg fun _ _ => abs_nonneg _)) hr
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    have h3 := upper_margin z a d
    simp only [base,obs,total_plus,total_scale] at hf h0 h2 h3 ⊢
    rw [h0]
    linarith only [hf,h2,h3,hr]
  · have h1 := bias_eq K ha hd
    specialize hp b hb hd
    simp only [base,obs,total_plus,total_scale] at hf h1 hp ⊢
    rw [hf,h1]
    linarith only [hp]

theorem exceptional_impossibility (K : Kernel V) (hv : Visible K borda)
    (hm : 4 ≤ Fintype.card V) (d : V) : Fiber K wins (univ.erase d) := by
  have h := visible_gap K hv hm
  let W := fun a => Classical.choose (all_opponents K h a d)
  have hW (a : V) := Classical.choose_spec (all_opponents K h a d)
  apply fiber_of_raw K wins_stable _ (base K d (envelope W))
  intro a ha
  have hd := (mem_erase.mp ha).1
  refine ⟨base K d (envelope W) + W a,positive_raw K d _ (reserved W a),?_,
    retain K hd _ (reserved W a) ((hW a).2 hd)⟩
  funext i j
  have hz : obs (W a) K.p i j = 0 := (hW a).1 i j
  simp only [obs] at hz
  simp only [obs,total_plus,hz,add_zero]

end Improvement
