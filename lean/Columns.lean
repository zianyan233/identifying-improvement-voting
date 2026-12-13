import Alternating
import Mathlib.Data.Finset.Max

/-!
# Visible Borda forces two different circulation coefficients

The first three ranks suffice, except that the second triple can use one
later rank as its last element. Zero entries of the kernel are allowed.
-/
noncomputable section
namespace Improvement
open Finset
variable {V : Type*} [Fintype V] [LinearOrder V]

theorem borda_strict {j k : V} (h : j < k) : borda k < borda j := by
  unfold borda
  refine sum_lt_sum ?_ ⟨k,mem_univ _,?_⟩
  · intro i _
    by_cases hi : k < i
    · simp [ahead,hi,h.trans hi]
    · simp only [ahead,if_neg hi]; split <;> simp
  · simp [ahead,h]

theorem nonneg_borda (j : V) : 0 ≤ borda j := by
  unfold borda
  refine sum_nonneg fun i _ => ?_
  unfold ahead
  split <;> simp

theorem visible_drop (K : Kernel V) (h : Visible K borda)
    {j k : V} (hj : K.first < j) (hjk : j < k) : K.col k < K.col j := by
  obtain ⟨c,hc⟩ := h
  have hstep := borda_strict hjk
  rw [hc _ hj.ne',hc _ (hj.trans hjk).ne'] at hstep
  have hp : 0 < c * K.col j := by
    rw [← hc _ hj.ne']
    exact (nonneg_borda k).trans_lt (borda_strict hjk)
  have hj0 : 0 ≤ K.col j := by
    rw [Kernel.col,K.diag,if_neg hj.ne',sub_zero]
    exact sum_nonneg fun i _ => K.nonneg i j
  have hpos : 0 < c := lt_of_not_ge fun hn =>
    (not_le_of_gt hp) (mul_nonpos_of_nonpos_of_nonneg hn hj0)
  exact lt_of_mul_lt_mul_left hstep hpos.le

def rest (K : Kernel V) (j k : V) : Finset V := ((univ.erase K.first).erase j).erase k

structure Head (K : Kernel V) where
  j : V
  k : V
  first : K.first < j
  step : j < k
  later : ∀ i ∈ rest K j k, k < i

theorem head_exists (K : Kernel V) (h : 3 ≤ Fintype.card V) : Nonempty (Head K) := by
  let A := (univ : Finset V).erase K.first
  have hA : A.card = Fintype.card V - 1 := by
    simp only [A,card_erase_of_mem (mem_univ _),card_univ]
  have ha : A.Nonempty := card_pos.mp (by omega)
  let j := A.min' ha
  have hj : j ∈ A := min'_mem _ _
  let B := A.erase j
  have hB : B.card = A.card - 1 := card_erase_of_mem hj
  have hb : B.Nonempty := card_pos.mp (by omega)
  let k := B.min' hb
  have hk : k ∈ B := min'_mem _ _
  have h1 := lt_of_le_of_ne (K.least j) (mem_erase.mp hj).1.symm
  have h2 : j < k :=
    lt_of_le_of_ne (min'_le A k (mem_erase.mp hk).2) (mem_erase.mp hk).1.symm
  refine ⟨⟨j,k,h1,h2,?_⟩⟩
  intro i hi
  change i ∈ B.erase k at hi
  exact lt_of_le_of_ne (min'_le B i (mem_erase.mp hi).2) (mem_erase.mp hi).1.symm

namespace Head
variable {K : Kernel V} (H : Head K)

theorem jmem : H.j ∈ univ.erase K.first := mem_erase.mpr ⟨H.first.ne',mem_univ _⟩

theorem kmem : H.k ∈ (univ.erase K.first).erase H.j :=
  mem_erase.mpr ⟨H.step.ne',mem_erase.mpr ⟨(H.first.trans H.step).ne',mem_univ _⟩⟩

theorem count : (rest K H.j H.k).card = Fintype.card V - 3 := by
  unfold rest
  rw [card_erase_of_mem H.kmem,card_erase_of_mem H.jmem,
    card_erase_of_mem (mem_univ _),card_univ]
  omega

theorem split_sum (f : V → ℝ) :
    ∑ i, f i = f K.first + (f H.j + (f H.k + ∑ i ∈ rest K H.j H.k, f i)) := by
  unfold rest
  rw [← add_sum_erase univ f (mem_univ K.first),
    ← add_sum_erase _ f H.jmem,← add_sum_erase _ f H.kmem]

theorem row_two : K.p H.j K.first = 1 := by
  have h := K.row H.j
  have z : ∑ i ∈ rest K H.j H.k, K.p H.j i = 0 :=
    sum_eq_zero fun i hi => K.above _ _ (H.step.trans (H.later i hi))
  rw [H.split_sum,z,K.diag,if_neg H.first.ne',K.above _ _ H.step] at h
  simpa using h

theorem row_three : K.p H.k K.first + K.p H.k H.j = 1 := by
  have h := K.row H.k
  have z : ∑ i ∈ rest K H.j H.k, K.p H.k i = 0 :=
    sum_eq_zero fun i hi => K.above _ _ (H.later i hi)
  rw [H.split_sum,z,K.diag,if_neg (H.first.trans H.step).ne'] at h
  simpa using h

theorem col_two : K.col H.j = K.p H.k H.j + ∑ i ∈ rest K H.j H.k, K.p i H.j := by
  rw [Kernel.col,H.split_sum,K.above _ _ H.first]
  ring

theorem col_three : K.col H.k = ∑ i ∈ rest K H.j H.k, K.p i H.k := by
  rw [Kernel.col,H.split_sum,K.above _ _ (H.first.trans H.step),K.above _ _ H.step]
  ring

theorem force_gap (h : K.col H.k < K.col H.j)
    (hne : (rest K H.j H.k).Nonempty) : Gap K := by
  have ex : ∃ i ∈ rest K H.j H.k, K.p i H.k < K.p H.k H.j + K.p i H.j := by
    by_contra hx
    have hh : ∀ i ∈ rest K H.j H.k, K.p H.k H.j + K.p i H.j ≤ K.p i H.k :=
      fun i hi => le_of_not_gt fun he => hx ⟨i,hi,he⟩
    have hs := sum_le_sum hh
    rw [sum_add_distrib] at hs
    obtain ⟨k,hk⟩ := hne
    have hc : K.p H.k H.j ≤ ∑ _ ∈ rest K H.j H.k, K.p H.k H.j :=
      single_le_sum (f := fun _ => K.p H.k H.j) (fun _ _ => K.nonneg _ _) hk
    rw [H.col_three,H.col_two] at h
    linarith only [h,hs,hc]
  obtain ⟨i,hi,he⟩ := ex
  refine ⟨⟨K.first,H.j,H.k,H.first,H.step⟩,⟨H.j,H.k,i,H.step,H.later i hi⟩,?_⟩
  change K.p H.k H.j + K.p i H.k - K.p i H.j <
    K.p H.j K.first + K.p H.k H.j - K.p H.k K.first
  linarith only [he,H.row_two,H.row_three]

end Head

theorem visible_gap (K : Kernel V) (h : Visible K borda)
    (hm : 4 ≤ Fintype.card V) : Gap K := by
  obtain ⟨H⟩ := head_exists K (by omega)
  apply H.force_gap (visible_drop K h H.first H.step)
  rw [← card_pos,H.count]
  omega

end Improvement
