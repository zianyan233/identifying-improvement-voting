import Columns

/-! # The two- and three-candidate endpoints -/
noncomputable section
namespace Improvement
open Finset
variable {V : Type*} [Fintype V] [LinearOrder V]

theorem two_ranks (K : Kernel V) (h : Fintype.card V ≤ 2) (i : V) :
    i = K.first ∨ i = K.last := by
  have hl : K.last ∈ (univ : Finset V).erase K.first :=
    mem_erase.mpr ⟨K.lt.ne',mem_univ _⟩
  have e : ((univ : Finset V).erase K.first).erase K.last = ∅ := by
    rw [← card_eq_zero,card_erase_of_mem hl,card_erase_of_mem (mem_univ _),card_univ]
    omega
  by_cases he : i = K.first
  · exact .inl he
  right
  by_contra hh
  have hi : i ∈ ((univ : Finset V).erase K.first).erase K.last :=
    mem_erase.mpr ⟨hh,mem_erase.mpr ⟨he,mem_univ _⟩⟩
  rw [e] at hi
  exact notMem_empty _ hi

theorem two_pair (K : Kernel V) (h : Fintype.card V ≤ 2)
    (w : Weight V) {a b : V} (hne : a ≠ b) : obs w ahead a b = obs w K.p b b := by
  simp only [obs,total,item]
  refine sum_congr rfl fun σ _ => ?_
  have hσ := σ.injective.ne hne
  rw [K.diag]
  rcases two_ranks K h (σ b) with hb|hb
  · have ht := lt_of_le_of_ne (K.least (σ a)) (fun e => hσ (e.symm.trans hb.symm))
    simp [ahead,hb,ht]
  · simp [ahead,hb,K.lt.ne',not_lt.mpr (K.greatest (σ a))]

namespace Head
variable {K : Kernel V} (H : Head K)

theorem no_tail (hm : Fintype.card V = 3) : rest K H.j H.k = ∅ := by
  rw [← card_eq_zero,H.count,hm]

theorem three_ranks (hm : Fintype.card V = 3) (i : V) :
    i = K.first ∨ i = H.j ∨ i = H.k := by
  by_cases h : i = K.first
  · exact .inl h
  by_cases hj : i = H.j
  · exact .inr (.inl hj)
  right; right
  by_contra hk
  have hi : i ∈ rest K H.j H.k :=
    mem_erase.mpr ⟨hk,mem_erase.mpr ⟨hj,mem_erase.mpr ⟨h,mem_univ _⟩⟩⟩
  rw [H.no_tail hm] at hi
  exact notMem_empty _ hi

theorem three_borda (hm : Fintype.card V = 3) :
    borda K.first = 2 ∧ borda H.j = 1 ∧ borda H.k = 0 := by
  have h (x : V) : borda x = ahead K.first x + (ahead H.j x + ahead H.k x) := by
    unfold borda
    rw [H.split_sum,H.no_tail hm,sum_empty,add_zero]
  simp [h,ahead,H.first,H.step,H.first.trans H.step,not_lt.mpr H.first.le,
    not_lt.mpr H.step.le,not_lt.mpr (H.first.trans H.step).le]
  ring

theorem positive_return (hm : Fintype.card V = 3) (hv : Visible K borda) :
    0 < K.p H.k H.j := by
  have h := visible_drop K hv H.first H.step
  rw [H.col_three,H.col_two,H.no_tail hm] at h
  simpa only [sum_empty,add_zero] using h

theorem pair_entry (hm : Fintype.card V = 3) {i j : V} (h : i ≠ j) :
    2*K.p H.k H.j*ahead i j =
      K.p i j + (2*K.p H.k H.j - 1)*K.p j j +
      K.p H.k H.j*(1 + K.p i i - borda i) := by
  obtain ⟨h1,h2,h3⟩ := H.three_borda hm
  have hk := H.first.trans H.step
  have h11 : (1:ℝ)+1 = 2 := by ring
  rcases H.three_ranks hm i with rfl|rfl|rfl <;>
    rcases H.three_ranks hm j with rfl|rfl|rfl <;>
    first
    | exact False.elim (h rfl)
    | simp [ahead,h1,h2,h3,h11,K.diag,H.first.ne',hk.ne',H.first,H.step,hk,
        not_lt.mpr H.first.le,not_lt.mpr H.step.le,not_lt.mpr hk.le,
        K.above _ _ H.first,K.above _ _ H.step,K.above _ _ hk] <;>
        linarith only [H.row_two,H.row_three]

theorem pair_identity (hm : Fintype.card V = 3) (w : Weight V) {a b : V} (h : a ≠ b) :
    2*K.p H.k H.j*obs w ahead a b =
      obs w K.p a b + (2*K.p H.k H.j - 1)*obs w K.p b b +
      K.p H.k H.j*(mass w + obs w K.p a a - score w borda a) := by
  simp only [obs,total,item,mass,score,rank,Finset.mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun σ _ => ?_
  calc
    _ = w σ * (2*K.p H.k H.j*ahead (σ a) (σ b)) := by ring
    _ = _ := by rw [H.pair_entry hm (σ.injective.ne h)]; ring

end Head

theorem small_recovery (K : Kernel V) (hm : Fintype.card V ≤ 3) (hv : Visible K borda)
    {w z : Weight V} (e : obs w K.p = obs z K.p) {a b : V} (h : a ≠ b) :
    obs w ahead a b = obs z ahead a b := by
  by_cases he : Fintype.card V ≤ 2
  · rw [two_pair K he w h,two_pair K he z h,e]
  have h3 : Fintype.card V = 3 := by omega
  obtain ⟨H⟩ := head_exists K h3.ge
  apply mul_left_cancel₀ (mul_pos (show (0:ℝ) < 2 by linarith) (H.positive_return h3 hv)).ne'
  rw [H.pair_identity h3 w h,H.pair_identity h3 z h,e,same_mass K e,recover K hv e]

end Improvement
