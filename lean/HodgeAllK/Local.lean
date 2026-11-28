import HodgeAllK.Coordinates

open Finset Matrix HodgeMonotonicity
namespace HodgeAllK

variable {n j : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem not_clique_pair {a b : Fin n} {s : Finset (Fin n)} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) (hn : ¬ G.Adj a b) : ¬ Clique G s := fun h => hn (h _ ha _ hb hab)

theorem single_nonedge {x : Chain n (j+1)} (hp : 0 < lambdaUp G j)
    (he : Eigen G (j+1) (lambdaUp G j) x) {s : Finset (Fin n)} {a b : Fin n}
    (hs : Clique G s) (ha : a ∈ common G s) (hb : b ∈ common G s)
    (hab : a ≠ b) (hn : ¬ G.Adj a b) : cobd x.ext (insert a (insert b s)) = 0 := by
  have hna := notMem_of_common ha
  have hnb := notMem_of_common hb
  have hna' : a ∉ insert b s := by simp [hab, hna]
  by_cases hd : s.card = j+1
  · let π : Face n (j+1+1) := ⟨insert a (insert b s), by simp [hna', hnb, hd]⟩
    have hbad : π ∉ cliqueFaces G (j+1+1) := fun h => hn ((mem_cliqueFaces G π).mp h a
      (mem_insert_self ..) b (mem_insert_of_mem (mem_insert_self ..)) hab)
    have good (v : Fin n) (hv : v ∈ common G s) :
        insert v s ∈ (cliqueFaces G (j+1)).image Subtype.val := by
      let f : Face n (j+1) := ⟨insert v s, by simp [notMem_of_common hv, hd]⟩
      exact (mem_image_val_iff _ f).mpr ((mem_cliqueFaces G f).mpr
        ((clique_insert (notMem_of_common hv)).mpr ⟨hs, hv⟩))
    have hω : omegaN ((cliqueFaces G (j+1)).image Subtype.val) π.1 ≤ j+1 := by
      refine le_trans ?_ hd.le
      apply card_le_card
      intro u hu
      obtain ⟨hu, hm⟩ := mem_filter.mp hu
      change u ∈ insert a (insert b s) at hu
      rcases mem_insert.mp hu with rfl | hu
      · exact False.elim (hm (by simpa [π, hna'] using good b hb))
      rcases mem_insert.mp hu with rfl | hu
      · exact False.elim (hm (by simpa only [π, insert_comm a u, erase_insert (show u ∉ insert a s by simp [hab.symm, hnb])] using good a ha))
      exact hu
    exact (cobd_ext_eq_coface x π).trans ((witness_characterization G hp he).2.2.1 π hbad hω)
  · apply x.hom.cobd
    simp [hna', hnb, hd]

/-- With orientations included, adjoining either end of the missing edge
gives the same contracted coordinate. This also covers zero coordinates. -/
theorem partner {x : Chain n (j+1)} (hp : 0 < lambdaUp G j)
    (he : Eigen G (j+1) (lambdaUp G j) x) {s : Finset (Fin n)} {a b : Fin n}
    (hs : Clique G s) (ha : a ∈ common G s) (hb : b ∈ common G s) (hn : ¬ G.Adj a b) :
    contr a x.ext s = contr b x.ext s := by
  by_cases hab : a = b
  · rw [hab]
  have h := single_nonedge hp he hs ha hb hab hn
  rw [pair_facet_sum _ hab (notMem_of_common ha) (notMem_of_common hb) (fun u hu => ?_),
    paired_signs _ hab (notMem_of_common ha) (notMem_of_common hb)] at h
  · exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (sign_ne _ _) (sign_ne _ _)))).symm
  · by_contra hh
    apply not_clique_pair (a := a) (b := b) _ _ hab hn (clique_of_support hp.ne' he hh)
    · simp [ne_of_mem_of_not_mem hu (notMem_of_common ha) |>.symm]
    · simp [ne_of_mem_of_not_mem hu (notMem_of_common hb) |>.symm]

noncomputable def vertexSupport (f : Ext n) : Finset (Fin n) := by
  classical
  exact univ.filter fun z => ∃ s : Finset (Fin n), f s ≠ 0 ∧ z ∈ s

theorem mem_vertexSupport {f : Ext n} {u : Fin n} :
    u ∈ vertexSupport f ↔ ∃ s, f s ≠ 0 ∧ u ∈ s := by classical simp [vertexSupport]

theorem contr_support {f : Ext n} {w : Fin n} {s : Finset (Fin n)} :
    contr w f s ≠ 0 ↔ w ∉ s ∧ f (insert w s) ≠ 0 := by
  by_cases h : w ∈ s <;> simp [contr_apply, h, sign_ne]

theorem no_near_miss {x : Chain n (j+1)} (hp : 0 < lambdaUp G j)
    (he : Eigen G (j+1) (lambdaUp G j) x) {w z : Fin n} (hwz : G.Adj w z)
    (hz : z ∉ vertexSupport (contr w x.ext)) {s : Finset (Fin n)} (hs : contr w x.ext s ≠ 0) :
    (misses G s z).card ≠ 1 := by
  intro hm
  obtain ⟨a, ha⟩ := card_eq_one.mp hm
  have ham : a ∈ misses G s z := by rw [ha]; exact mem_singleton_self _
  obtain ⟨has, hza⟩ := mem_filter.mp ham
  have hzs : z ∉ s := fun h => hz (mem_vertexSupport.mpr ⟨s, hs, h⟩)
  obtain ⟨hws, hx⟩ := contr_support.mp hs
  have hcl := clique_of_support hp.ne' he hx
  let g := insert w (s.erase a)
  have hsub : g ⊆ insert w s := insert_subset_insert _ (erase_subset ..)
  have hcg : Clique G g := fun _ hb _ hc => hcl _ (hsub hb) _ (hsub hc)
  have hag : a ∉ g := by simp [g, ne_of_mem_of_not_mem has hws]
  have hann : a ∈ common G g := mem_common.mpr fun v hv =>
    hcl a (mem_insert_of_mem has) v (hsub hv) (fun h => hag (h ▸ hv))
  have hzn : z ∈ common G g := by
    apply mem_common.mpr
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hwz.symm
    · by_contra hn
      have hvm : v ∈ misses G s z := mem_filter.mpr ⟨mem_of_mem_erase hv, hn⟩
      rw [ha, mem_singleton] at hvm
      exact (mem_erase.mp hv).1 hvm
  have hpz := partner hp he hcg hann hzn (fun h => hza h.symm)
  have hanc : contr a x.ext g ≠ 0 := by
    apply contr_support.mpr
    refine ⟨hag, ?_⟩
    simpa only [g, insert_comm a w, insert_erase has] using hx
  have hnew := contr_support.mp (hpz ▸ hanc)
  have hsw : contr w x.ext (insert z (s.erase a)) ≠ 0 := by
    apply contr_support.mpr
    refine ⟨by simp [hwz.ne, notMem_mono (erase_subset ..) hws], ?_⟩
    simpa only [g, insert_comm z w] using hnew.2
  exact hz (mem_vertexSupport.mpr ⟨_, hsw, mem_insert_self ..⟩)

end HodgeAllK
