import HodgeAllK.Elementary

open Finset Matrix SimpleGraph HodgeMonotonicity
namespace HodgeAllK

variable {n j : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem const_on_component {V β : Type*} {K : SimpleGraph V} (f : V → β)
    (h : ∀ a b, K.Adj a b → f a = f b) {a b : V}
    (he : K.connectedComponentMk a = K.connectedComponentMk b) : f a = f b := by
  obtain ⟨p⟩ := ConnectedComponent.exact he
  clear he
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

theorem coface_exists {k : ℕ} {m : ℝ} {x : Chain n k} (hm : 0 < m) (hx : x ≠ 0)
    (he : Eigen G k m x) : ∃ σ ∈ cliqueFaces G (k+1), cobd x.ext σ.1 ≠ 0 := by
  by_contra! hn
  have hz : upQuad n k (cliqueFaces G (k+1)) x = 0 := by
    rw [upQuad_eq]
    exact sum_eq_zero fun σ hσ => by rw [hn σ hσ, zero_pow (by decide : 2 ≠ 0)]
  have hp : 0 < normSq x := by rw [← dotProduct_self_eq_normSq]; exact dot_self_pos hx
  exact (mul_pos hm hp).ne' ((eigen_quad G he).symm.trans hz)

theorem component_contractions {x : Chain n (j+1)} (hp : 0 < lambdaUp G j)
    (el : Elementary G (j+1) (lambdaUp G j) x) {τ : Face n (j+1)} (ht : x τ ≠ 0)
    {a b : (U_set G τ : Set (Fin n))}
    (hc : (G.induce (U_set G τ : Set (Fin n)))ᶜ.connectedComponentMk a =
      (G.induce (U_set G τ : Set (Fin n)))ᶜ.connectedComponentMk b) :
    contr a.val x.ext = contr b.val x.ext := by
  apply const_on_component (fun v : (U_set G τ : Set (Fin n)) => contr v.val x.ext) _ hc
  intro p q h
  have hn : ¬ G.Adj p.val q.val := h.2
  funext s
  have forward (p q : (U_set G τ : Set (Fin n))) (hpq : ¬ G.Adj p.val q.val)
      (hs : contr p.val x.ext s ≠ 0) : contr p.val x.ext s = contr q.val x.ext s := by
    have hx := (contr_support.mp hs).2
    have ⟨hcl, hnbr⟩ := (clique_insert (contr_support.mp hs).1).mp (clique_of_support hp.ne' el.2.1 hx)
    have hq : q.val ∉ vertexSupport (contr p.val x.ext) := by
      intro hqs
      obtain ⟨t, hnt, hqt⟩ := mem_vertexSupport.mp hqs
      obtain ⟨hpt, hxt⟩ := contr_support.mp hnt
      exact hpq (mem_common.mp ((clique_insert hpt).mp (clique_of_support hp.ne' el.2.1 hxt)).2 _ hqt)
    have hvis : q.val ∈ visible G (insert p.val s) := by
      rw [raw_u_constancy hp el hx (show x.ext τ.1 ≠ 0 by rwa [Chain.ext_face])]
      exact q.property
    exact partner hp el.2.1 hcl hnbr ((apex_visible hp el.2.1 hs hq).mpr hvis) hpq
  by_cases h1 : contr p.val x.ext s ≠ 0
  · exact forward p q hn h1
  by_cases h2 : contr q.val x.ext s ≠ 0
  · exact (forward q p (fun h => hn h.symm) h2).symm
  simp_all

/-- A nonzero coface meets each complement component of the common U in at most one vertex.
The identity for contraction of a coboundary transfers constancy from x to its coboundary. -/
theorem elementary_join {x : Chain n (j+1)} (hp : 0 < lambdaUp G j)
    (el : Elementary G (j+1) (lambdaUp G j) x) {τ : Face n (j+1)} (ht : x τ ≠ 0) :
    IsKJoin G (j+1) (U_set G τ) := by
  classical
  obtain ⟨σ, hσ, hn⟩ := coface_exists hp el.1 el.2.1
  have hcl := (mem_cliqueFaces G σ).mp hσ
  obtain ⟨a, ha, hx⟩ : ∃ a ∈ σ.1, x.ext (σ.1.erase a) ≠ 0 := by
    by_contra! hz
    apply hn
    rw [cobd_eq_sum]
    exact sum_eq_zero fun v hv => by rw [hz v hv, mul_zero]
  have hsub : σ.1 ⊆ U_set G τ := by
    intro u hu
    change u ∈ visible G τ.1
    rw [← raw_u_constancy hp el hx (show x.ext τ.1 ≠ 0 by rwa [Chain.ext_face])]
    by_cases hua : u = a
    · subst a
      apply mem_visible.mpr ∘ Or.inr
      have hcommon : u ∈ common G (σ.1.erase u) := mem_common.mpr fun v hv =>
        hcl u hu v (mem_of_mem_erase hv) (mem_erase.mp hv).1.symm
      simp [common_of_no_miss.mpr hcommon]
    · exact mem_visible.mpr (Or.inl (mem_erase.mpr ⟨hua, hu⟩))
  let K := (G.induce (U_set G τ : Set (Fin n)))ᶜ
  let c := fun v : σ.1 => K.connectedComponentMk ⟨v.val, hsub v.property⟩
  have hinj : Function.Injective c := by
    intro p q heq
    apply Subtype.ext
    by_contra hpq
    have eqc := component_contractions hp el ht heq
    let t := σ.1.erase p.val
    have hcc : contr p.val (cobd x.ext) t = contr q.val (cobd x.ext) t := by
      rw [contr_cobd, contr_cobd, eqc]
    have hpt : p.val ∉ t := notMem_erase _ _
    have hqt : q.val ∈ t := mem_erase.mpr ⟨Ne.symm hpq, q.property⟩
    have hnon : contr p.val (cobd x.ext) t ≠ 0 := contr_support.mpr ⟨hpt, by simpa [t, insert_erase p.property] using hn⟩
    exact hnon (hcc.trans (by simp [contr_apply, hqt]))
  have hcard := Nat.card_le_card_of_injective c hinj
  apply (isKJoin_iff G).mpr
  change j+1+2 ≤ Nat.card K.ConnectedComponent
  have hsize : Nat.card ↥σ.1 = j+1+2 := by rw [Nat.card_eq_fintype_card, Fintype.card_coe, σ.2]
  rwa [hsize] at hcard

theorem support_successor {x : Chain n (j+1)} (hp : 0 < lambdaUp G j)
    (he : Eigen G (j+1) (lambdaUp G j) x) {τ : Face n (j+1)} (ht : x τ ≠ 0) :
    ((U_set G τ).card : ℝ) = lambdaUp G j ∧ IsKJoin G (j+1) (U_set G τ) := by
  obtain ⟨e, hel, _, het⟩ := elementary_at he ht
  exact ⟨support_card hp he τ ht, elementary_join hp hel het⟩

theorem join_of_equality (hp : 0 < lambdaUp G j) (he : lambdaUp G (j+1) = lambdaUp G j) :
    ∃ U : Finset (Fin n), (U.card : ℝ) = lambdaUp G j ∧ IsKJoin G (j+1) U := by
  obtain ⟨x,hx,heig⟩ := eigen_exists G (he ▸ hp : 0 < lambdaUp G (j+1))
  rw [he] at heig
  obtain ⟨τ, ht⟩ : ∃ τ, x τ ≠ 0 := by simpa [funext_iff] using hx
  exact ⟨_, support_successor hp heig ht⟩

end HodgeAllK
