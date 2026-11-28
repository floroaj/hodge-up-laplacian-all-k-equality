import HodgeAllK.Cone

open Finset Matrix HodgeMonotonicity
namespace HodgeAllK

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

abbrev inClique (W s : Finset (Fin n)) := s ⊆ W ∧ Clique G s

/-- The induced up-Laplacian in inherited vertex order, extended by zero on other
rows and columns. Degree counts vertices of a chain face, including the empty face. -/
noncomputable def topOn (W : Finset (Fin n)) : ℕ → ℝ
  | 0 => W.card
  | j+1 => maxEig (isHermitian_upLaplacianMat n j (selected (inClique G W) (j+1)))

theorem selected_univ (j : ℕ) : selected (inClique G univ) j = cliqueFaces G j := by
  ext s
  simp [selected, inClique, cliqueFaces]

theorem topOn_univ (j : ℕ) : topOn G univ (j+1) = lambdaUp G j := by
  simp only [topOn, selected_univ, lambdaUp]

theorem topOn_nonneg (W : Finset (Fin n)) (d : ℕ) : 0 ≤ topOn G W d := by
  cases d with
  | zero => exact Nat.cast_nonneg _
  | succ j => exact maxEig_nonneg (posSemidef_upLaplacianMat ..) _

theorem rayleigh_on (W : Finset (Fin n)) {j : ℕ} (x : Chain n j) :
    upQuad n j (selected (inClique G W) (j+1)) x ≤ topOn G W (j+1) * normSq x := by
  simpa only [topOn, upLaplacianMat_quad, dotProduct_self_eq_normSq] using
    quad_le_of_maxEig_le (isHermitian_upLaplacianMat n j (selected (inClique G W) (j+1))) le_rfl x

theorem topOn_mono {B W : Finset (Fin n)} (h : B ⊆ W) (d : ℕ) : topOn G B d ≤ topOn G W d := by
  cases d with
  | zero => exact Nat.cast_le.mpr (card_le_card h)
  | succ j =>
    apply maxEig_le_of_quad _ (topOn_nonneg G W _)
    intro x
    rw [upLaplacianMat_quad, dotProduct_self_eq_normSq]
    refine le_trans ?_ (rayleigh_on G W x)
    apply sum_le_sum_of_subset_of_nonneg
    · intro s hs
      exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hs).2.1).trans h, (mem_filter.mp hs).2.2⟩
    · exact fun _ _ _ => sq_nonneg _

theorem induced_downClosed (W : Finset (Fin n)) (j : ℕ) :
    DownClosed (selected (inClique G W) j) (selected (inClique G W) (j+1)) := by
  intro σ hσ τ ht
  obtain ⟨hs, hc⟩ := (mem_filter.mp hσ).2
  exact mem_filter.mpr ⟨mem_univ _, ht.trans hs, fun _ ha _ hb => hc _ (ht ha) _ (ht hb)⟩

/-- On the actual clique faces in W, the induced matrix is exactly the principal
block of the ambient matrix and its largest eigenvalue is the same. -/
theorem induced_block (W : Finset (Fin n)) (j : ℕ) :
    maxEig (posSemidef_upLaplacianSub n j (selected (inClique G W) j)
      (selected (inClique G W) (j+1))).isHermitian = topOn G W (j+1) :=
  maxEig_subcomplex_upLaplacian_eq n j _ _ (induced_downClosed G W j)

theorem topOn_step (W : Finset (Fin n)) (j : ℕ) : topOn G W (j+1+1) ≤ topOn G W (j+1) :=
  maxEig_upLaplacianMat_le n j _ _ (induced_downClosed G W (j+1))

theorem dual_bound (W : Finset (Fin n)) {j : ℕ} {f : Ext n} (hf : Hom (j+1+1) f)
    (hs : ∀ s, f s ≠ 0 → inClique G W s) : nsq (bd f) ≤ topOn G W (j+1) * nsq f := by
  let F := selected (inClique G W) (j+1)
  have hh : ∀ s, s ∉ F.image Subtype.val → f s = 0 := by
    intro s hn
    by_contra hx
    have hc : s.card = j+1+1 := by_contra fun h => hx (hf _ h)
    let σ : Face n (j+1) := ⟨s,hc⟩
    exact hn ((mem_image_val_iff F σ).mpr (mem_filter.mpr ⟨mem_univ _, hs _ hx⟩))
  have hhodge := raw_hodge (F.image Subtype.val) ∅ (by simp) (topOn_nonneg G W (j+1))
    (rawHyp F (rayleigh_on G W)) f hf hh
  simpa only [sum_empty, zero_add] using hhodge

theorem project_energy {j : ℕ} (P : Finset (Fin n) → Prop) [DecidablePred P] (x : Chain n j) :
    nsq (project P (cobd x.ext)) = upQuad n j (selected P (j+1)) x := by
  let f := project P (cobd x.ext)
  have hh := hom_project (P := P) x.hom.cobd
  have h := normSq_eq_nsq (fun s : Face n (j+1) => f s.1)
  rw [Chain.ext_eq_of_hom hh] at h
  rw [← h, upQuad_eq, selected, sum_filter]
  apply sum_congr rfl
  intro s _
  by_cases hs : P s.1 <;> simp [f, project, hs]

theorem dual_attained (W : Finset (Fin n)) {d : ℕ} (hp : 0 < topOn G W d) :
    ∃ f : Ext n, Hom (d+1) f ∧ (∀ s, f s ≠ 0 → inClique G W s) ∧
      0 < nsq f ∧ nsq (bd f) = topOn G W d * nsq f := by
  classical
  cases d with
  | zero =>
    let e : Ext n := Pi.single ∅ (1 : ℝ)
    have eh : Hom 0 e := by intro s hs; simp [e, show s ≠ ∅ from fun h => hs (h ▸ card_empty)]
    have ei : inside ∅ e := by
      intro s hs
      by_contra h
      exact hs (by have hne : s ≠ ∅ := fun h0 => h (h0 ▸ Subset.rfl); simp [e, hne])
    have en : nsq e = 1 := by simp [e, nsq_eq, Pi.single_apply]
    have eb : bd e = 0 := by funext s; simp [bd, contr_apply, e]
    refine ⟨raise W e, raise_hom eh W, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨v, hv, hvs, hn⟩ := raise_support hs
      have hz := Subset.antisymm (ei _ hn) (empty_subset _)
      have heq : s = {v} := by rw [← insert_erase hvs, hz]; rfl
      simp [heq, inClique, hv, Clique]
    · simpa only [norm_raise ei (disjoint_empty_right W), en, mul_one, topOn] using hp
    · rw [norm_bd_raise ei (disjoint_empty_right W), norm_raise ei (disjoint_empty_right W), eb, en]
      simp [topOn, nsq_eq, sq]
  | succ j =>
    let P := inClique G W
    let F := selected P (j+1)
    have hne : Nonempty (Face n j) := by
      by_contra h
      exact hp.ne' (maxEig_of_isEmpty _ h)
    obtain ⟨(x : Chain n j), hx, he⟩ := exists_mulVec_eq_maxEig (isHermitian_upLaplacianMat n j F)
    let f := project P (cobd x.ext)
    have hq : nsq f = topOn G W (j+1) * nsq x.ext := by
      rw [show nsq f = _ from project_energy P x, ← upLaplacianMat_quad, he, dotProduct_smul,
        smul_eq_mul, dotProduct_self_eq_normSq, normSq_eq_nsq]
      rfl
    have hb : bd f = fun s => topOn G W (j+1) * x.ext s := by
      rw [show bd f = _ from (lap_selected P x).symm, he]
      funext s
      exact ext_smul _ _ _
    have hn : 0 < nsq x.ext := by rw [← normSq_eq_nsq, ← dotProduct_self_eq_normSq]; exact dot_self_pos hx
    refine ⟨f, hom_project x.hom.cobd, ?_, hq ▸ mul_pos hp hn, ?_⟩
    · intro s hs
      by_contra h
      exact hs (by simp [f, project, show ¬ P s from h])
    · rw [hb, hq, nsq_eq, nsq_eq, mul_sum, mul_sum]
      exact sum_congr rfl fun _ _ => by ring

/-- Lemma A, in its stronger disjoint-set form. At d=0 the predecessor
is augmented and equals the number of vertices of B. -/
theorem cone_bound {I B W : Finset (Fin n)} (hi : I.Nonempty) (hd : Disjoint I B)
    (hiW : I ⊆ W) (hbW : B ⊆ W) (hc : ∀ i ∈ I, ∀ b ∈ B, G.Adj i b)
    (d : ℕ) (hp : 0 < topOn G B d) : (I.card : ℝ) + topOn G B d ≤ topOn G W (d+1) := by
  obtain ⟨f, hf, hs, hn, hbd⟩ := dual_attained G B hp
  have hin : inside B f := fun s h => (hs s h).1
  have h := dual_bound G W (raise_hom hf I) (f := raise I f) (fun s hh => by
    obtain ⟨v, hvI, hvs, hnon⟩ := raise_support hh
    obtain ⟨hsub, hcl⟩ := hs _ hnon
    rw [← insert_erase hvs]
    refine ⟨insert_subset (hiW hvI) (hsub.trans hbW), (clique_insert (notMem_erase _ _)).mpr
      ⟨hcl, mem_common.mpr (fun b hb => hc v hvI b (hsub hb))⟩⟩)
  rw [norm_bd_raise hin hd, norm_raise hin hd, hbd] at h
  have hpos : 0 < (I.card : ℝ) * nsq f := mul_pos (Nat.cast_pos.mpr (card_pos.mpr hi)) hn
  apply (mul_le_mul_iff_left₀ hpos).mp
  convert h using 1; ring

end HodgeAllK
