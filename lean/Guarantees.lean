import Exceptional
import Small

/-! # Sharp randomized guarantees on the promised winner problem -/
noncomputable section
namespace Improvement
open Finset
variable {V : Type*} [Fintype V] [LinearOrder V]

def Lottery (R : Table V → V → ℝ) : Prop :=
  (∀ q a, 0 ≤ R q a) ∧ (∀ q, ∑ a, R q a = 1)

/-- There is a rule guaranteeing 1/n, while every rule has an instance
with success at most 1/n. The denominators are cleared in both clauses. -/
def Sharp (K : Kernel V) (T : Weight V → V → Prop) (n : ℕ) : Prop :=
  (∃ R, Lottery R ∧ ∀ w a, prob w → T w a → 1 ≤ (n : ℝ) * R (obs w K.p) a) ∧
  (∀ R, Lottery R → ∃ w a, prob w ∧ T w a ∧ (n : ℝ) * R (obs w K.p) a ≤ 1)

theorem from_panels {K : Kernel V} {T : Weight V → V → Prop} {S : Finset V}
    (hf : Fiber K T S) (hn : S.Nonempty) (L : Table V → Finset V)
    (counts : ∀ q, (L q).card = S.card)
    (covers : ∀ w a, T w a → a ∈ L (obs w K.p)) : Sharp K T S.card := by
  have dn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  let R := fun q a => if a ∈ L q then (S.card : ℝ)⁻¹ else 0
  refine ⟨⟨R,⟨?_,?_⟩,?_⟩,?_⟩
  · intro q a
    unfold R
    split
    · exact (inv_pos.mpr dn).le
    · exact le_rfl
  · intro q
    unfold R
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,counts,nsmul_eq_mul,
      mul_inv_cancel₀ dn.ne']
  · intro w a _ h
    unfold R
    rw [if_pos (covers w a h),mul_inv_cancel₀ dn.ne']
  · intro R hR
    obtain ⟨w,a,hw,_,h,ht⟩ := pigeonhole hf hn R hR.1 hR.2
    exact ⟨w,a,hw,h,ht⟩

theorem full_sharp {K : Kernel V} {T : Weight V → V → Prop}
    (hf : Fiber K T univ) : Sharp K T (Fintype.card V) := by
  have h := from_panels hf ⟨K.first,mem_univ _⟩ (fun _ => univ)
    (fun _ => rfl) (fun _ _ _ => mem_univ _)
  simpa only [card_univ] using h

theorem positional_classification (K : Kernel V) {s : V → ℝ} (hl : s K.last = 0) :
    (Visible K s ∧ ∃ A : Table V → V, ∀ w a, score w s a ≤ score w s (A (obs w K.p))) ∨
    (¬ Visible K s ∧ Sharp K (lead s) (Fintype.card V)) := by
  by_cases h : Visible K s
  · refine .inl ⟨h,?_⟩
    obtain ⟨c,hc⟩ := h
    let val : Table V → V → ℝ := fun q a =>
      (s K.first - c*K.col K.first - c)*q a a + c*∑ b, q b a
    have ex (q : Table V) : ∃ a, ∀ b, val q b ≤ val q a := by
      obtain ⟨a,_,ha⟩ := exists_max_image univ (val q) ⟨K.first,mem_univ _⟩
      exact ⟨a,fun b => ha b (mem_univ _)⟩
    refine ⟨fun q => Classical.choose (ex q),?_⟩
    intro w a
    rw [recover_formula K s hc,recover_formula K s hc]
    exact Classical.choose_spec (ex (obs w K.p)) a
  · exact .inr ⟨h,full_sharp (positional_impossibility K hl h)⟩

theorem exceptional_sharp (K : Kernel V) (hv : Visible K borda)
    (hm : 4 ≤ Fintype.card V) : Sharp K wins (Fintype.card V - 1) := by
  have ex (q : Table V) : ∃ a, ∀ w, obs w K.p = q → ¬ wins w a := by
    by_cases he : ∃ v, obs v K.p = q
    · obtain ⟨v,rfl⟩ := he
      exact exclude_one K hv v
    · exact ⟨K.first,fun w hw => False.elim (he ⟨w,hw⟩)⟩
  let L := fun q => univ.erase (Classical.choose (ex q))
  let S := (univ : Finset V).erase K.last
  have count (i : V) : (univ.erase i).card = Fintype.card V - 1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ]
  have hs : S.Nonempty := ⟨K.first,mem_erase.mpr ⟨K.lt.ne,mem_univ _⟩⟩
  rw [← count K.last]
  refine from_panels (exceptional_impossibility K hv hm K.last) hs L
    (fun q => (count _).trans (count _).symm) ?_
  intro w a h
  refine mem_erase.mpr ⟨?_,mem_univ _⟩
  intro e
  have hban := Classical.choose_spec (ex (obs w K.p)) w rfl
  exact hban (e ▸ h)

theorem small_deterministic (K : Kernel V) (hv : Visible K borda)
    (hm : Fintype.card V ≤ 3) :
    ∃ A : Table V → V, ∀ w a, wins w a → A (obs w K.p) = a := by
  have ex (q : Table V) : ∃ a, ∀ w b, obs w K.p = q → wins w b → a = b := by
    by_cases he : ∃ u x, obs u K.p = q ∧ wins u x
    · obtain ⟨u,x,rfl,hx⟩ := he
      refine ⟨x,?_⟩
      intro w b e h
      by_contra hne
      have hy := h x hne
      rw [small_recovery K hm hv e (Ne.symm hne),small_recovery K hm hv e hne] at hy
      exact (not_lt_of_ge (hx b (Ne.symm hne)).le) hy
    · exact ⟨K.first,fun w b e h => False.elim (he ⟨w,b,e,h⟩)⟩
  exact ⟨fun q => Classical.choose (ex q),fun w a h =>
    Classical.choose_spec (ex (obs w K.p)) w a rfl h⟩

/-- All ordered kernels, independent of bandwidth. In the third case the
candidate identified by the deterministic selector is the strict Condorcet winner. -/
theorem condorcet_classification (K : Kernel V) :
    (¬ Visible K borda ∧ Sharp K wins (Fintype.card V)) ∨
    (Visible K borda ∧ 4 ≤ Fintype.card V ∧ Sharp K wins (Fintype.card V - 1)) ∨
    (Visible K borda ∧ Fintype.card V ≤ 3 ∧
      ∃ A : Table V → V, ∀ w a, wins w a → A (obs w K.p) = a) := by
  by_cases h : Visible K borda
  · by_cases hm : 4 ≤ Fintype.card V
    · exact .inr (.inl ⟨h,hm,exceptional_sharp K h hm⟩)
    · have he : Fintype.card V ≤ 3 := by omega
      exact .inr (.inr ⟨h,he,small_deterministic K h he⟩)
  · exact .inl ⟨h,full_sharp (condorcet_impossibility K h)⟩

end Improvement
