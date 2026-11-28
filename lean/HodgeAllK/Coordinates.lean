import HodgeAllK.Spectral

open Finset Matrix HodgeMonotonicity
namespace HodgeAllK

variable {n : ℕ}

abbrev Clique (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b

def common (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Finset (Fin n)) :=
  univ.filter fun u => ∀ v ∈ s, G.Adj u v

theorem mem_common {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {s : Finset (Fin n)} {u} :
    u ∈ common G s ↔ ∀ v ∈ s, G.Adj u v := by simp [common]

theorem notMem_of_common {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {s : Finset (Fin n)} {u}
    (hu : u ∈ common G s) : u ∉ s := fun h => G.loopless.irrefl u (mem_common.mp hu u h)

theorem clique_insert {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {s : Finset (Fin n)} {u}
    (hu : u ∉ s) : Clique G (insert u s) ↔ Clique G s ∧ u ∈ common G s := by
  rw [mem_common]
  constructor
  · intro hc
    exact ⟨fun a ha b hb => hc a (mem_insert_of_mem ha) b (mem_insert_of_mem hb),
      fun v hv => hc _ (mem_insert_self ..) v (mem_insert_of_mem hv) (fun h => hu (h ▸ hv))⟩
  · rintro ⟨hc, h⟩ a ha b hb hab
    rcases mem_insert.mp ha with rfl | has
    · rcases mem_insert.mp hb with rfl | hbs
      · exact (hab rfl).elim
      · exact h _ hbs
    · rcases mem_insert.mp hb with rfl | hbs
      · exact (h _ has).symm
      · exact hc _ has _ hbs hab

def selected (P : Finset (Fin n) → Prop) [DecidablePred P] (j : ℕ) : Finset (Face n j) :=
  univ.filter (fun s => P s.1)

def project (P : Finset (Fin n) → Prop) [DecidablePred P] (x : Ext n) : Ext n :=
  fun s => if P s then x s else 0

theorem hom_project {P : Finset (Fin n) → Prop} [DecidablePred P] {x : Ext n} {d : ℕ}
    (hx : Hom d x) : Hom d (project P x) := by
  intro s hs
  simp [project, hx s hs]

theorem pointwise_gram {j : ℕ} (F : Finset (Face n (j+1))) (x : Chain n j) (t : Face n j) :
    (upLaplacianMat n j F *ᵥ x) t = ∑ σ ∈ F, vVec σ t * coface x σ := by
  simp only [mulVec, dotProduct, upLaplacianMat, Matrix.of_apply, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [← vVec_dot, mul_sum]
  exact sum_congr rfl fun i _ => mul_assoc ..

theorem lap_selected {j : ℕ} (P : Finset (Fin n) → Prop) [DecidablePred P] (x : Chain n j) :
    Chain.ext (upLaplacianMat n j (selected P (j+1)) *ᵥ x) = bd (project P (cobd x.ext)) := by
  have hh : Hom (j+1) (bd (project P (cobd x.ext))) := (hom_project x.hom.cobd).bd
  rw [← Chain.ext_eq_of_hom hh]
  congr 1
  funext t
  rw [pointwise_gram]
  simp_rw [vVec_eq, sum_mul]
  rw [sum_comm, bd_ext_eq_raw]
  where
    bd_ext_eq_raw (t : Face n j) : bd (project P (cobd x.ext)) t.1 =
        ∑ u ∈ t.1ᶜ, ∑ σ ∈ selected P (j+1),
          (if insert u t.1 = σ.1 then insertSign u t.1 else 0) * coface x σ := by
      unfold bd
      have h (u : Fin n) (hu : u ∉ t.1) :
          ∑ σ ∈ selected P (j+1), (if insert u t.1 = σ.1 then insertSign u t.1 else 0) *
            coface x σ = insertSign u t.1 * project P (cobd x.ext) (insert u t.1) := by
        let f : Face n (j+1) := ⟨insert u t.1, by simp [card_insert_of_notMem hu, t.2]⟩
        have he (σ : Face n (j+1)) : insert u t.1 = σ.1 ↔ σ = f :=
          ⟨fun h => Subtype.ext h.symm, fun h => congrArg Subtype.val h.symm⟩
        simp_rw [he, ite_mul, zero_mul]
        rw [sum_ite_eq']
        change (if f ∈ selected P (j+1) then _ else _) = _
        simp only [selected, mem_filter, mem_univ, true_and, project]
        change (if P f.1 then _ else _) = _ * (if P f.1 then cobd x.ext f.1 else _)
        rw [cobd_ext_eq_coface]
        split <;> simp
      simp only [contr_apply]
      rw [← sum_filter_not_add_sum_filter univ (fun u => u ∈ t.1)]
      have heq : univ.filter (fun u => u ∉ t.1) = t.1ᶜ := by ext; simp
      rw [heq]
      have hz : (∑ u ∈ univ.filter (fun u => u ∈ t.1),
          if u ∈ t.1 then (0 : ℝ) else insertSign u t.1 * project P (cobd x.ext) (insert u t.1)) = 0 :=
        sum_eq_zero fun u hu => by simp [(mem_filter.mp hu).2]
      rw [hz, add_zero]
      exact sum_congr rfl fun u hu => by rw [ite_eq_right (mem_compl.mp hu), h u (mem_compl.mp hu)]

theorem ext_lap {j : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Chain n j) :
    Chain.ext (lap G j *ᵥ x) = bd (project (Clique G) (cobd x.ext)) := lap_selected (Clique G) x

theorem eq_ext_eigen {j : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {x : Chain n j}
    {m : ℝ} (he : Eigen G j m x) (s : Finset (Fin n)) :
    bd (project (Clique G) (cobd x.ext)) s = m * x.ext s := by
  rw [← ext_lap, he, ext_smul]

theorem clique_of_support {j : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {x : Chain n j}
    {m : ℝ} (hm : m ≠ 0) (he : Eigen G j m x) {s} (hs : x.ext s ≠ 0) : Clique G s := by
  by_cases hc : s.card = j+1
  · let f : Face n j := ⟨s, hc⟩
    apply (mem_cliqueFaces G f).mp
    by_contra h
    exact hs ((Chain.ext_face x f).trans (eigen_support G hm he f h))
  · exact (hs (x.hom s hc)).elim

theorem sign_ne (w : Fin n) (s : Finset (Fin n)) : insertSign w s ≠ 0 := by
  intro h
  have := insertSign_mul_self w s
  simp [h] at this

theorem pair_facet_sum (f : Ext n) {s : Finset (Fin n)} {a b : Fin n}
    (hab : a ≠ b) (ha : a ∉ s) (hb : b ∉ s)
    (hz : ∀ u ∈ s, f ((insert a (insert b s)).erase u) = 0) :
    cobd f (insert a (insert b s)) =
      insertSign a (insert b s) * f (insert b s) + insertSign b (insert a s) * f (insert a s) := by
  have h : a ∉ insert b s := by simp [hab, ha]
  rw [cobd_eq_sum, sum_insert h, sum_insert hb]
  rw [sum_eq_zero (fun u hu => by rw [hz u hu, mul_zero]), add_zero]
  have e : (insert a (insert b s)).erase b = insert a s := by
    rw [insert_comm a b, erase_insert (by simp [hab.symm, hb])]
  rw [e, erase_insert h]

theorem paired_signs (f : Ext n) {s : Finset (Fin n)} {a b : Fin n}
    (hab : a ≠ b) (ha : a ∉ s) (hb : b ∉ s) :
    insertSign a (insert b s) * f (insert b s) + insertSign b (insert a s) * f (insert a s) =
    insertSign a (insert b s) * insertSign b s * (contr b f s - contr a f s) := by
  simp only [contr_apply, ite_eq_right ha, ite_eq_right hb]
  have ha2 := insertSign_mul_self a s
  have hb2 := insertSign_mul_self b s
  have hh := insertSign_anticomm hab ha hb
  linear_combination (norm := ring_nf)
    -(insertSign a (insert b s) * f (insert b s)) * (hb2) +
    (insertSign a s * f (insert a s)) * hh -
    (insertSign b (insert a s) * f (insert a s)) * ha2

end HodgeAllK
