import Feedback

/-!
# A rank tilt with zero feedback

A signed change depending only on one candidate's rank vanishes on every
query if it has zero total, zero first coordinate and zero column moment.
Permutation symmetry is applied to the *actual* table, including its diagonal.
-/
noncomputable section
namespace Improvement
open Finset
variable {V : Type*} [Fintype V] [LinearOrder V]

def Invisible (K : Kernel V) (z : V → ℝ) : Prop :=
  z K.first = 0 ∧ (∑ i, z i) = 0 ∧ (∑ i, z i * K.col i) = 0

theorem Kernel.col_last (K : Kernel V) : K.col K.last = 0 := by
  unfold Kernel.col
  rw [sum_eq_single K.last,sub_self]
  · exact fun i _ h => K.above i K.last (lt_of_le_of_ne (K.greatest i) h)
  · exact fun h => False.elim (h (mem_univ _))

def contrast (i j l : V) (r t : ℝ) (x : V) : ℝ :=
  (if x = i then r else 0) - (if x = j then t else 0) + (if x = l then t-r else 0)

theorem contrast_dot (i j l : V) (r t : ℝ) (f : V → ℝ) :
    ∑ x, contrast i j l r t x * f x = r*f i - t*f j + (t-r)*f l := by
  simp [contrast,add_mul,sub_mul,ite_mul,sum_add_distrib,sum_sub_distrib]

theorem contrast_hidden (K : Kernel V) {i j : V} (hi : i ≠ K.first) (hj : j ≠ K.first)
    {r t : ℝ} (h : r*K.col i = t*K.col j) :
    Invisible K (contrast i j K.last r t) := by
  refine ⟨?_,?_,?_⟩
  · simp [contrast,Ne.symm hi,Ne.symm hj,K.lt.ne]
  · have e := contrast_dot i j K.last r t (fun _ => 1)
    simp only [mul_one] at e
    rw [e]
    ring
  · rw [contrast_dot,K.col_last,h]
    ring

theorem invisible_direction (K : Kernel V) {s : V → ℝ}
    (hl : s K.last = 0) (hn : ¬ Visible K s) :
    ∃ z : V → ℝ, Invisible K z ∧ 0 < ∑ i, z i * s i := by
  have chooseBad : ∀ c : ℝ, ∃ i, i ≠ K.first ∧ s i ≠ c * K.col i := by
    intro c
    by_contra h
    exact hn ⟨c,fun i hi => Classical.byContradiction fun he => h ⟨i,hi,he⟩⟩
  have sep : ∃ z : V → ℝ, Invisible K z ∧ (∑ i, z i * s i) ≠ 0 := by
    by_cases h : ∃ j, j ≠ K.first ∧ K.col j ≠ 0
    · obtain ⟨j,hj,hp⟩ := h
      obtain ⟨i,hi,he⟩ := chooseBad (s j/K.col j)
      refine ⟨_,contrast_hidden K hi hj (mul_comm (K.col j) (K.col i)),?_⟩
      rw [contrast_dot,hl,mul_zero,add_zero,sub_ne_zero]
      intro eq
      apply he
      rw [div_mul_eq_mul_div,eq_div_iff hp]
      exact (mul_comm _ _).trans (eq.trans (mul_comm _ _))
    · obtain ⟨i,hi,he⟩ := chooseBad 0
      have h0 : K.col i = 0 := Classical.byContradiction fun h1 => h ⟨i,hi,h1⟩
      refine ⟨_,contrast_hidden K hi hi (r := 1) (t := 0) (by rw [h0]; ring),?_⟩
      simp only [zero_mul] at he
      simpa [contrast_dot,hl] using he
  obtain ⟨z,⟨ht,hz,hp⟩,ne⟩ := sep
  rcases ne.lt_or_gt with h|h
  · refine ⟨fun i => -z i,⟨by simp [ht],by simp [sum_neg_distrib,hz],
        by simp [sum_neg_distrib,hp]⟩,?_⟩
    simpa [sum_neg_distrib] using neg_pos.mpr h
  · exact ⟨z,⟨ht,hz,hp⟩,h⟩

omit [LinearOrder V] in
theorem collapse {f : V → ℝ} (a : V) (hz : ∑ i, f i = 0)
    (h : ∀ i, f i = 0 ∨ f i = f a) : f a = 0 := by
  rcases le_total 0 (f a) with ha|ha
  · apply (sum_eq_zero_iff_of_nonneg (s := univ) (f := f) ?_).mp hz a (mem_univ _)
    intro i _
    rcases h i with e|e
    · exact e.ge
    · exact e.symm ▸ ha
  · apply (sum_eq_zero_iff_of_nonpos (s := univ) (f := f) ?_).mp hz a (mem_univ _)
    intro i _
    rcases h i with e|e
    · exact e.le
    · exact e.symm ▸ ha

theorem tilt_sum (z : V → ℝ) (hz : ∑ i, z i = 0) (X : Weight V) :
    ∑ a, total (rank z a) X = 0 := by
  unfold total rank
  rw [sum_comm]
  refine sum_eq_zero fun σ _ => ?_
  rw [← Finset.sum_mul,Equiv.sum_comp σ,hz,zero_mul]

theorem tilt_mass (z : V → ℝ) (hz : ∑ i, z i = 0) (a : V) : mass (rank z a) = 0 := by
  apply collapse (f := fun b => mass (rank z b)) a
  · simpa only [total_unit] using tilt_sum z hz (fun _ => 1)
  · intro b
    right
    simpa only [rank,Equiv.trans_apply,Equiv.swap_apply_left,mass] using
      reindex (Equiv.swap a b) (rank z a)

theorem tilt_obs (z : V → ℝ) (p : Table V) (a b c : V) (e : Ballot V) :
    obs (rank z (e a)) p (e b) (e c) = obs (rank z a) p b c :=
  reindex e (fun σ => z (σ a) * p (σ b) (σ c))

theorem tilt_score (z s : V → ℝ) (a b : V) (e : Ballot V) :
    score (rank z (e a)) s (e b) = score (rank z a) s b :=
  reindex e (fun σ => z (σ a) * s (σ b))

theorem favorite_sum (z s : V → ℝ) :
    (∑ a, score (rank z a) s a) = ∑ _ : Ballot V, ∑ i, z i * s i := by
  simp only [score,total,rank]
  rw [sum_comm]
  exact sum_congr rfl fun σ _ => Equiv.sum_comp σ (fun i => z i * s i)

theorem favorite_zero (z s : V → ℝ) (h : ∑ i, z i * s i = 0)
    (a : V) : score (rank z a) s a = 0 := by
  apply collapse (f := fun b => score (rank z b) s b) a
  · rw [favorite_sum,h]; simp
  · intro b
    right
    simpa only [Equiv.swap_apply_left] using tilt_score z s a a (Equiv.swap a b)

theorem favorite_pos (z s : V → ℝ) (h : 0 < ∑ i, z i * s i)
    (a : V) : 0 < score (rank z a) s a := by
  have h1 : 0 < ∑ b, score (rank z b) s b := by
    rw [favorite_sum]
    exact sum_pos (fun _ _ => h) ⟨Equiv.refl V,mem_univ _⟩
  by_contra hn
  apply (not_le_of_gt h1)
  refine sum_nonpos fun b _ => ?_
  have he : score (rank z b) s b = score (rank z a) s a := by
    simpa only [Equiv.swap_apply_left] using tilt_score z s a a (Equiv.swap a b)
  rw [he]
  exact le_of_not_gt hn

theorem tilt_null (K : Kernel V) {z : V → ℝ} (h : Invisible K z)
    (a b c : V) : obs (rank z a) K.p b c = 0 := by
  obtain ⟨ht,hz,hc⟩ := h
  have diag (i : V) : z i * K.p i i = 0 := by
    rw [K.diag]
    by_cases e : i = K.first <;> simp [e,ht]
  have self (x : V) : obs (rank z x) K.p x x = 0 :=
    sum_eq_zero fun σ _ => diag (σ x)
  have out (x y : V) : obs (rank z x) K.p x y = 0 := by
    by_cases e : y = x
    · rw [e]; exact self x
    apply collapse (f := fun v => obs (rank z x) K.p x v) y
    · rw [conserved,tilt_mass z hz]
    intro i
    by_cases hi : i = x
    · left; rw [hi]; exact self x
    right
    simpa only [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (Ne.symm e) (Ne.symm hi)] using
      tilt_obs z K.p x x y (Equiv.swap y i)
  have inp (x y : V) : obs (rank z x) K.p y x = 0 := by
    by_cases e : y = x
    · rw [e]; exact self x
    apply collapse (f := fun v => obs (rank z x) K.p v x) y
    · rw [incoming]
      apply favorite_zero
      simpa only [Kernel.col,mul_sub,diag,sub_zero] using hc
    intro i
    by_cases hi : i = x
    · left; rw [hi]; exact self x
    right
    simpa only [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (Ne.symm e) (Ne.symm hi)] using
      tilt_obs z K.p x y x (Equiv.swap y i)
  by_cases hab : a = b
  · rw [hab]; exact out b c
  by_cases hac : a = c
  · rw [hac]; exact inp c b
  apply collapse (f := fun v => obs (rank z v) K.p b c) a
  · exact tilt_sum z hz (item K.p b c)
  intro i
  by_cases ib : i = b
  · left; rw [ib]; exact out b c
  by_cases ic : i = c
  · left; rw [ic]; exact inp c b
  right
  simpa only [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm ib),
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm ic)] using tilt_obs z K.p a b c (Equiv.swap a i)

theorem competitor_neg (z s : V → ℝ) (hz : ∑ i, z i = 0)
    (h : 0 < ∑ i, z i * s i) (a b : V) (hne : b ≠ a) : score (rank z a) s b < 0 := by
  by_contra hh
  have hpos : 0 < ∑ x, score (rank z x) s b := by
    refine sum_pos' ?_ ⟨b,mem_univ _,favorite_pos z s h b⟩
    intro i _
    by_cases e : b = i
    · rw [← e]; exact (favorite_pos z s h b).le
    have he := tilt_score z s a b (Equiv.swap a i)
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hne e] at he
    rw [he]
    exact le_of_not_gt hh
  exact hpos.ne' (tilt_sum z hz (rank s b))

end Improvement
