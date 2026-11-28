import HodgeAllK.Joins

open Finset Matrix SimpleGraph HodgeMonotonicity
namespace HodgeAllK

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The induced graph with isolated vertices added outside W. -/
def padded (W : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj a b := a ∈ W ∧ b ∈ W ∧ G.Adj a b
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.2.2⟩

instance paddedDecidable (W : Finset (Fin n)) : DecidableRel (padded G W).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ G.Adj _ _))

theorem padded_faces (W : Finset (Fin n)) (j : ℕ) :
    cliqueFaces (padded G W) (j+1) = selected (inClique G W) (j+1) := by
  ext s
  rw [mem_cliqueFaces]
  simp only [selected, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    refine ⟨?_, fun a ha b hb hab => (h a ha b hb hab).2.2⟩
    intro a ha
    obtain ⟨b,hb,hab⟩ := exists_mem_ne (s := s.val) (by rw [s.2]; omega) a
    exact (h a ha b hb hab.symm).1
  · rintro ⟨h, hc⟩ a ha b hb hab
    exact ⟨h ha,h hb,hc _ ha _ hb hab⟩

theorem padded_lambda (W : Finset (Fin n)) (j : ℕ) :
    lambdaUp (padded G W) j = topOn G W (j+1) := by
  unfold lambdaUp topOn
  congr 1
  rw [padded_faces]

theorem induced_graph_value (W : Finset (Fin n)) :
    topOn G W 1 = maxEig ((G.induce (W : Set (Fin n))).isHermitian_lapMatrix ℝ) := by
  let K := padded G W
  let H := G.induce (W : Set (Fin n))
  rw [← padded_lambda G W 0, lambda_zero]
  change maxEig (K.isHermitian_lapMatrix ℝ) = maxEig (H.isHermitian_lapMatrix ℝ)
  have E (x : Fin n → ℝ) : lapQ K x = lapQ H (fun v => x v) := (lapQ_induce G W x).symm
  apply le_antisymm
  · apply maxEig_le_of_quad _ (maxEig_lap_nonneg H)
    intro x
    have e := E x
    rw [lapQ_eq, lapQ_eq] at e
    have hl := lap_rayleigh H (fun v => x v)
    have hd := dot_sub_le W x
    exact ((mul_right_inj' (two_ne_zero : (2:ℝ) ≠ 0)).mp e).le.trans
      (hl.trans (mul_le_mul_of_nonneg_left hd (maxEig_lap_nonneg H)))
  · apply maxEig_le_of_quad _ (maxEig_lap_nonneg K)
    intro y
    let x := extSet (W : Set (Fin n)) y
    have hxy : (fun i : (W : Set (Fin n)) => x i.val) = y := extSet_restrict _ _
    have hd := dot_restrict (W : Set (Fin n)) x (extSet_zero _ y)
    have e := E x
    rw [hxy, lapQ_eq, lapQ_eq] at e
    rw [hxy] at hd
    rw [hd]
    exact ((mul_right_inj' (two_ne_zero : (2:ℝ) ≠ 0)).mp e).symm.le.trans (lap_rayleigh K x)

theorem augmented_step (W : Finset (Fin n)) : topOn G W 1 ≤ topOn G W 0 := by
  rw [induced_graph_value]
  exact (maxEig_lap_le_card (G.induce (W : Set (Fin n)))).trans_eq (congrArg Nat.cast (Fintype.card_coe W))

/-- F5. A positive graph-Laplacian ceiling forces two distinct complementary components. -/
theorem graph_base {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hp : 0 < (Fintype.card V : ℝ)) (he : maxEig (H.isHermitian_lapMatrix ℝ) = Fintype.card V) :
    2 ≤ Nat.card Hᶜ.ConnectedComponent := by
  classical
  have hN : 0 < Fintype.card V := by exact_mod_cast hp
  have : Nonempty V := Fintype.card_pos_iff.mp hN
  obtain ⟨x, hx, heig⟩ := exists_mulVec_eq_maxEig (H.isHermitian_lapMatrix ℝ)
  rw [he] at heig
  have hq := lapQ_add_compl H x
  rw [sum_sum_sq_sub, lapQ_eq, heig, dotProduct_smul, smul_eq_mul, dot_self_eq] at hq
  have hs : ∑ i, x i = 0 := by nlinarith [lapQ_nonneg Hᶜ x, sq_nonneg (∑ i, x i)]
  have hker := lap_compl_mulVec_of_eig H heig hs
  rw [sub_self, zero_smul] at hker
  obtain ⟨a,b,hneq⟩ : ∃ a b, x a ≠ x b := by
    by_contra! eq
    apply hx
    funext i
    have Hs : ∑ v : V, x v = (Fintype.card V : ℝ) * x i := by
      calc _ = ∑ _ : V, x i := sum_congr rfl fun v _ => eq v i
           _ = _ := by simp
    exact (mul_eq_zero.mp (Hs.symm.trans hs)).resolve_left hp.ne'
  have hd : Hᶜ.connectedComponentMk a ≠ Hᶜ.connectedComponentMk b := fun h =>
    hneq ((Hᶜ.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hker) _ _ (ConnectedComponent.exact h))
  have := Finset.one_lt_card_iff.mpr ⟨_,_,mem_univ _,mem_univ _,hd⟩
  rw [Nat.card_eq_fintype_card]
  rw [card_univ] at this
  omega

end HodgeAllK
