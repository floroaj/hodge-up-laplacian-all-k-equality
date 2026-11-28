import HodgeAllK.Descent

open Finset Matrix SimpleGraph HodgeMonotonicity
namespace HodgeAllK

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

def NecessaryAt (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (j : ℕ) : Prop :=
  0 < lambdaUp G j → lambdaUp G (j+1) = lambdaUp G j →
    ∃ U : Finset (Fin n), (U.card : ℝ) = lambdaUp G j ∧ IsKJoin G (j+1) U

omit [DecidableRel G.Adj] in
theorem unpad_parts {B C : Finset (Fin n)} {r : ℕ} (hr : 2 ≤ r) (h : Parts (padded G B) C r) :
    C ⊆ B ∧ Parts G C r := by
  obtain ⟨c,cov,cross⟩ := h
  have pick (i : ℕ) (hi : i < r) := mem_image.mp (show i ∈ C.image c from cov ▸ mem_range.mpr hi)
  obtain ⟨u,hu,cu⟩ := pick 0 (by omega)
  obtain ⟨v,hv,cv⟩ := pick 1 (by omega)
  refine ⟨?_, c,cov,fun _ ha _ hb hne => (cross _ ha _ hb hne).2.2⟩
  intro a ha
  by_cases h : c a = 0
  · exact (cross _ ha _ hv (by omega)).1
  · exact (cross _ ha _ hu (by omega)).1

/-- Proposition 5.4. Only necessity one dimension lower is supplied to this
step. In the augmented case the lower hypothesis is empty and F5 is applied. -/
theorem induction_step (j : ℕ) (I : Finset (Fin n)) (hi : I.Nonempty)
    (hp : 0 < lambdaUp G j - I.card)
    (hl : lambdaUp G j - I.card ≤ topOn G (common G I) (j+1))
    (ih : ∀ p, j = p+1 → NecessaryAt (padded G (common G I)) p) :
    ∃ U : Finset (Fin n), (U.card : ℝ) = lambdaUp G j ∧ IsKJoin G (j+1) U := by
  let B := common G I
  have hmon : topOn G B (j+1) ≤ topOn G B j := by
    cases j with
    | zero => exact augmented_step G B
    | succ p => exact topOn_step G B p
  have hpos : 0 < topOn G B j := hp.trans_le (hl.trans hmon)
  have ha := lemma_A I hi j hpos
  change (I.card : ℝ) + topOn G B j ≤ lambdaUp G j at ha
  change lambdaUp G j - I.card ≤ topOn G B (j+1) at hl
  have heq : topOn G B (j+1) = topOn G B j := by linarith
  have hval : topOn G B j = lambdaUp G j - I.card := by linarith
  have lower : ∃ C ⊆ B, (C.card : ℝ) = topOn G B j ∧ Parts G C (j+2) := by
    cases j with
    | zero =>
      have hN : (Fintype.card (B : Set (Fin n)) : ℝ) = topOn G B 0 := congrArg Nat.cast (Fintype.card_coe B)
      have hmu := (induced_graph_value G B).symm.trans heq
      have hd := graph_base (G.induce (B : Set (Fin n))) (hN ▸ hpos) (hmu.trans hN.symm)
      exact ⟨B,Subset.rfl,rfl,(parts_iff (by decide)).mpr hd⟩
    | succ p =>
      have h := ih p rfl
      obtain ⟨C,cv,cj⟩ := h (by rwa [padded_lambda]) (by rwa [padded_lambda, padded_lambda])
      obtain ⟨sub, parts⟩ := unpad_parts (B := B) (by omega) ((parts_iff (by omega)).mpr ((isKJoin_iff _).mp cj))
      exact ⟨C,sub,cv.trans (padded_lambda G B p),parts⟩
  obtain ⟨C,sub,cv,parts⟩ := lower
  have dis : Disjoint I C := (common_disjoint (G := G) I).mono_right sub
  have hu := add_part hi dis (fun a ha b hb => (mem_common.mp (sub hb) a ha).symm) parts
  refine ⟨I ∪ C, ?_, (isKJoin_iff G).mpr ((parts_iff (by omega)).mp hu)⟩
  rw [card_union_of_disjoint dis, Nat.cast_add, cv, hval]
  ring

theorem nonzero_apex {j : ℕ} {x : Chain n (j+1)} (hx : x ≠ 0) : ∃ w, contraction w x ≠ 0 := by
  by_contra! h
  have e := normSq_sum_contraction x
  have z (w) : normSq (contraction w x) = 0 := by rw [h, normSq]; simp
  rw [sum_eq_zero (fun w _ => z w)] at e
  have p : 0 < normSq x := by rw [← dotProduct_self_eq_normSq]; exact dot_self_pos hx
  exact (mul_pos (by positivity : 0 < (j : ℝ)+2) p).ne e

/-- The source proof of necessity, by induction through J-constant apices. -/
theorem necessity_by_induction (j : ℕ) :
    ∀ (K : SimpleGraph (Fin n)) [DecidableRel K.Adj], NecessaryAt K j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro K _ hp heq
    obtain ⟨x,hx,he⟩ := eigen_exists K (heq ▸ hp : 0 < lambdaUp K (j+1))
    rw [heq] at he
    obtain ⟨e,el⟩ := elementary_exists hx he
    obtain ⟨w,hw⟩ := nonzero_apex el.1
    obtain ⟨t,ht⟩ : ∃ t, contraction w e t ≠ 0 := by simpa [funext_iff] using hw
    have hrt : contr w e.ext t.1 ≠ 0 := by rwa [← contraction_ext, Chain.ext_face]
    let I := J K (contr w e.ext) t.1
    obtain ⟨hwi,_,hpos,hlo⟩ := gll hp el.2.1 w hw (I := I)
      (fun _ hs => j_constancy hp el w hs hrt)
    exact induction_step j I ⟨w,hwi⟩ hpos hlo (fun p h => ih p (by omega) _)

-- Both directions refer to the same fixed predecessor spectral value.
theorem main_theorem {k : ℕ} (hk : 1 ≤ k) (hp : 0 < lambdaUp G (k-1)) :
    lambdaUp G k = lambdaUp G (k-1) ↔
      ∃ U : Finset (Fin n), (U.card : ℝ) = lambdaUp G (k-1) ∧ IsKJoin G k U := by
  refine ⟨?_, join_sufficiency hk⟩
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  exact necessity_by_induction j G hp

theorem topOn_ceiling (W : Finset (Fin n)) (d : ℕ) : topOn G W d ≤ W.card := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    cases d with
    | zero => exact augmented_step G W
    | succ d => exact (topOn_step G W d).trans ih

/-- The support-form argument of the source: compress an elementary witness to its
common U, use Theorem 7.2 to reach the ceiling there, and apply necessity on the induced graph. -/
theorem induced_support_join {j : ℕ} {x : Chain n (j+1)} (hp : 0 < lambdaUp G j)
    (el : Elementary G (j+1) (lambdaUp G j) x) {τ : Face n (j+1)} (ht : x τ ≠ 0) :
    IsKJoin G (j+1) (U_set G τ) := by
  let U := U_set G τ
  let m := lambdaUp G j
  have hτ : x.ext τ.val ≠ 0 := by rwa [Chain.ext_face]
  have same {s} (hs : x.ext s ≠ 0) : visible G s = U := raw_u_constancy hp el hs hτ
  have subset {s} (hs : x.ext s ≠ 0) : common G s ⊆ U := by
    intro z hz
    rw [← same hs]
    apply mem_visible.mpr ∘ Or.inr
    simp [common_of_no_miss.mpr hz]
  have hin : inside U x.ext := fun _ hs v hv => same hs ▸ mem_visible.mpr (Or.inl hv)
  have hcard : (U.card : ℝ) = m := support_card hp el.2.1 τ ht
  have hq := rayleigh_identity hp.ne' el.2.1 hin
  have e : upQuad n (j+1) (selected (inClique G U) (j+1+1)) x = m * normSq x := by
    rw [hq, normSq, mul_sum]
    apply sum_congr rfl
    intro s _
    by_cases hs : x s = 0
    · simp [hs]
    · have h0 := sdiff_eq_empty_iff_subset.mpr (subset (s := s.val) (by rwa [Chain.ext_face]))
      simp [h0, m]
  have hl := rayleigh_on G U x
  rw [e] at hl
  have hn : 0 < normSq x := by rw [← dotProduct_self_eq_normSq]; exact dot_self_pos el.1
  have low := (mul_le_mul_iff_left₀ hn).mp hl
  have step := topOn_step G U j
  have bound := topOn_ceiling (G := G) U (j+1)
  rw [hcard] at bound
  have sat : topOn G U (j+1) = m := le_antisymm bound (low.trans step)
  have eq : topOn G U (j+1+1) = topOn G U (j+1) := le_antisymm step (sat ▸ low)
  obtain ⟨C,cv,cj⟩ := necessity_by_induction j (padded G U)
    (by rwa [padded_lambda, sat]) (by rwa [padded_lambda, padded_lambda])
  obtain ⟨hs, cp⟩ := unpad_parts (B := U) (by omega) ((parts_iff (by omega)).mpr ((isKJoin_iff _).mp cj))
  have ce : (C.card : ℝ) = U.card := cv.trans ((padded_lambda G U j).trans (sat.trans hcard.symm))
  have cu : C = U := eq_of_subset_of_card_le hs (by exact_mod_cast ce.symm.le)
  rw [cu] at cp
  exact (isKJoin_iff G).mpr ((parts_iff (by omega)).mp cp)

theorem support_form {k : ℕ} (hk : 1 ≤ k) (_heq : lambdaUp G k = lambdaUp G (k-1))
    (hp : 0 < lambdaUp G (k-1)) {x : Chain n k} (_hx : x ≠ 0) (he : Eigen G k (lambdaUp G (k-1)) x)
    {τ : Face n k} (ht : x τ ≠ 0) :
    ((U_set G τ).card : ℝ) = lambdaUp G (k-1) ∧ IsKJoin G k (U_set G τ) := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  obtain ⟨e,el,_,hτ⟩ := elementary_at he ht
  exact ⟨support_card hp he τ ht, induced_support_join hp el hτ⟩

end HodgeAllK
