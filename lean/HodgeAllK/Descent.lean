import HodgeAllK.GraphBase

open Finset Matrix SimpleGraph HodgeMonotonicity
namespace HodgeAllK

variable {n j : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem cobd_external {S s : Finset (Fin n)} {f : Ext n} (hf : inside S f) (hs : s ⊆ S)
    {u : Fin n} (hu : u ∉ S) : cobd f (insert u s) = insertSign u s * f s := by
  have hnu : u ∉ s := fun h => hu (hs h)
  rw [cobd_eq_sum, sum_insert hnu, erase_insert hnu]
  have hz (v) (hv : v ∈ s) : f ((insert u s).erase v) = 0 := by
    by_contra hh
    exact hu (hf _ hh (mem_erase.mpr ⟨(ne_of_mem_of_not_mem hv hnu).symm,mem_insert_self ..⟩))
  rw [sum_eq_zero (fun v hv => by rw [hz v hv, mul_zero]), add_zero]

theorem induced_coordinate {S s : Finset (Fin n)} {f : Ext n} (hf : inside S f)
    (hs : s ⊆ S) (hcl : Clique G s) :
    bd (project (Clique G) (cobd f)) s - bd (project (inClique G S) (cobd f)) s =
      ((common G s \ S).card : ℝ) * f s := by
  unfold bd
  rw [← sum_sub_distrib]
  calc
    _ = ∑ u, if u ∈ common G s \ S then f s else 0 := by
      apply sum_congr rfl
      intro u _
      by_cases hu : u ∈ S
      · have eq (hc : Clique G (insert u s)) : inClique G S (insert u s) := ⟨insert_subset hu hs, hc⟩
        by_cases h : Clique G (insert u s)
        · simp only [contr_apply, project, ite_eq_left h, ite_eq_left (eq h), sub_self, mem_sdiff,
            hu, not_true_eq_false, and_false, ↓reduceIte]
        · have hn : ¬ inClique G S (insert u s) := fun hh => h hh.2
          simp [contr_apply, project, h, hn, hu]
      · have hnu : u ∉ s := fun h => hu (hs h)
        have hn : ¬ inClique G S (insert u s) := fun h => hu (h.1 (mem_insert_self ..))
        simp only [contr_apply, ite_eq_right hnu, project, ite_eq_right hn, mul_zero, sub_zero,
          clique_insert hnu, mem_sdiff, hu, not_false_eq_true, and_true]
        by_cases hc : u ∈ common G s
        · rw [ite_eq_left (And.intro hcl hc), ite_eq_left hc, cobd_external hf hs hu, ← mul_assoc, insertSign_mul_self, one_mul]
        · simp [hc]
    _ = _ := by rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]

/-- Lemma 5.1, with the induced up-Laplacian represented in the inherited face order. -/
theorem rayleigh_identity {m : ℝ} {h : Chain n j} (hm : m ≠ 0) (he : Eigen G j m h)
    {S : Finset (Fin n)} (hs : inside S h.ext) :
    upQuad n j (selected (inClique G S) (j+1)) h =
      ∑ τ : Face n j, (m - ((common G τ.1 \ S).card : ℝ)) * h τ ^ 2 := by
  rw [← upLaplacianMat_quad]
  apply sum_congr rfl
  intro τ _
  by_cases ht : h τ = 0
  · simp [ht]
  have ht' : h.ext τ.1 ≠ 0 := by rwa [Chain.ext_face]
  have e := induced_coordinate hs (hs _ ht') (clique_of_support hm he ht')
  rw [eq_ext_eigen G he, ← lap_selected, Chain.ext_face, Chain.ext_face] at e
  linear_combination -(h τ) * e

omit [DecidableRel G.Adj] in
theorem clique_parts {s : Finset (Fin n)} (hs : Clique G s) : Parts G s s.card := by
  classical
  let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let c := fun u : Fin n => if hu : u ∈ s then (e ⟨u,hu⟩).val else 0
  have he (v : s) : c v.val = (e v).val := dite_eq_left v.property
  refine ⟨c, ?_, fun u hu v hv h => hs u hu v hv (fun eq => h (congrArg c eq))⟩
  ext i
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    rw [he ⟨v,hv⟩]
    exact mem_range.mpr (Fin.isLt _)
  · intro hi
    let t : Fin s.card := ⟨i,mem_range.mp hi⟩
    obtain ⟨u,hu⟩ := e.surjective t
    exact mem_image.mpr ⟨u.val,u.property,by rw [he u, hu]⟩

theorem topOn_pos_of_clique {B s : Finset (Fin n)} (d : ℕ) (hs : s.card = d+1) (hc : Clique G s)
    (hsub : s ⊆ B) : 0 < topOn G B d := by
  have hlow := join_bound d s (hs ▸ clique_parts hc)
  have hp : 0 < (s.card : ℝ) := by rw [hs]; positivity
  exact (hp.trans_le hlow).trans_le (topOn_mono G hsub d)

theorem common_disjoint (I : Finset (Fin n)) : Disjoint I (common G I) :=
  disjoint_left.mpr fun _ hi hc => (notMem_of_common hc) hi

/-- Lemma A at all levels, with the augmented predecessor when j=0. -/
theorem lemma_A (I : Finset (Fin n)) (hi : I.Nonempty) (j : ℕ) (hp : 0 < topOn G (common G I) j) :
    (I.card : ℝ) + topOn G (common G I) j ≤ lambdaUp G j := by
  rw [← topOn_univ]
  exact cone_bound G hi (common_disjoint I) (subset_univ _) (subset_univ _)
    (fun i hi _ hb => (mem_common.mp hb i hi).symm) _ hp

theorem lemma_A_augmented (I : Finset (Fin n)) (hi : I.Nonempty) (hn : (common G I).Nonempty) :
    (I.card : ℝ) + (common G I).card ≤ lambdaUp G 0 :=
  lemma_A I hi 0 (Nat.cast_pos.mpr (card_pos.mpr hn))

/-- Proposition 5.3. All terms including strict positivity are derived for
a nonzero J-constant contraction. -/
theorem gll {x : Chain n (j+1)} (hp : 0 < lambdaUp G j) (he : Eigen G (j+1) (lambdaUp G j) x)
    (w : Fin n) (hn : contraction w x ≠ 0) {I : Finset (Fin n)}
    (hc : ∀ s, contr w x.ext s ≠ 0 → J G (contr w x.ext) s = I) :
    w ∈ I ∧ vertexSupport (contr w x.ext) ⊆ common G I ∧
    0 < lambdaUp G j - (I.card : ℝ) ∧ lambdaUp G j - I.card ≤ topOn G (common G I) (j+1) := by
  let h := contraction w x
  let S := vertexSupport (contr w x.ext)
  have eh : Eigen G j (lambdaUp G j) h := (witness_characterization G hp he).2.2.2 w
  have hext : h.ext = contr w x.ext := contraction_ext w x
  obtain ⟨t, ht⟩ : ∃ t, h t ≠ 0 := by simpa [h, funext_iff] using hn
  have raw (s : Face n j) (hs : h s ≠ 0) : contr w x.ext s.val ≠ 0 := by rwa [← hext, Chain.ext_face]
  have hwS : w ∉ S := by
    intro hw
    obtain ⟨s,hv,hw'⟩ := mem_vertexSupport.mp hw
    exact (contr_support.mp hv).1 hw'
  have ht' := raw t ht
  have hcl := clique_of_support hp.ne' he (contr_support.mp ht').2
  have hsplit := (clique_insert (contr_support.mp ht').1).mp hcl
  have hwI : w ∈ I := hc _ ht' ▸ (mem_sdiff.mpr ⟨hsplit.2, hwS⟩ : w ∈ J G _ t.1)
  have hSN : S ⊆ common G I := by
    intro v hv
    obtain ⟨s,hs,hv⟩ := mem_vertexSupport.mp hv
    apply mem_common.mpr
    intro z hz
    have hzJ : z ∈ J G _ s := hc _ hs ▸ hz
    exact (mem_common.mp (mem_sdiff.mp hzJ).1 v hv).symm
  have hin : inside S h.ext := fun s hs v hv =>
    mem_vertexSupport.mpr ⟨s, hext ▸ hs, hv⟩
  have low := topOn_pos_of_clique j t.2 hsplit.1 ((hin _ (hext ▸ ht')).trans hSN)
  have hpos := lemma_A I ⟨w,hwI⟩ j low
  refine ⟨hwI,hSN,by linarith, ?_⟩
  have e := rayleigh_identity hp.ne' eh hin
  have eq : upQuad n j (selected (inClique G S) (j+1)) h =
      (lambdaUp G j - I.card) * normSq h := by
    rw [e, normSq, mul_sum]
    apply sum_congr rfl
    intro s _
    by_cases hs : h s = 0
    · simp [hs]
    · have hset : common G s.1 \ S = I := hc _ (raw s hs)
      rw [hset]
  have hh := rayleigh_on G S h
  rw [eq] at hh
  have hnorm : 0 < normSq h := by rw [← dotProduct_self_eq_normSq]; exact dot_self_pos hn
  exact ((mul_le_mul_iff_left₀ hnorm).mp hh).trans (topOn_mono G hSN _)

end HodgeAllK
