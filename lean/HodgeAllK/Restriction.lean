import HodgeAllK.Integrality

open Finset Matrix HodgeMonotonicity
namespace HodgeAllK

variable {n j : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem clique_visible {s : Finset (Fin n)} (hs : Clique G s) {z : Fin n} :
    z ∈ visible G s ↔ (misses G s z).card ≤ 1 := by
  rw [mem_visible]
  refine ⟨fun h => h.elim (fun hz => ?_) id, Or.inr⟩
  have sub : misses G s z ⊆ {z} := by
    intro a ha
    obtain ⟨has, hn⟩ := mem_filter.mp ha
    exact mem_singleton.mpr (by_contra (fun h => hn (hs z hz a has (Ne.symm h))))
  simpa using card_le_card sub

def restrictU (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {k : ℕ}
    (z : Fin n) (x : Chain n k) : Chain n k := maskVec (fun t => z ∈ U_set G t) x

theorem restrictU_ext {k : ℕ} (z : Fin n) (x : Chain n k) :
    (restrictU G z x).ext = project (fun s => z ∈ visible G s) x.ext := by
  rw [← Chain.ext_eq_of_hom (hom_project x.hom)]
  congr 1
  funext t
  by_cases h : z ∈ visible G t.1 <;> simp [restrictU, maskVec, U_set, project, Chain.ext_face, h]

theorem erase_visible {s : Finset (Fin n)} (hs : Clique G s) (z u : Fin n) :
    z ∈ visible G (s.erase u) ↔ ((misses G s z).erase u).card ≤ 1 := by
  rw [clique_visible (fun a ha b hb => hs a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))]
  simp [misses, filter_erase]

theorem restrict_coface {x : Chain n (j+1)} (hp : 0 < lambdaUp G j)
    (he : Eigen G (j+1) (lambdaUp G j) x) (z : Fin n) {s : Finset (Fin n)} (hs : Clique G s) :
    let f := project (fun t => z ∈ visible G t) x.ext
    cobd f s = 0 ∨ cobd f s = cobd x.ext s := by
  let f := project (fun t => z ∈ visible G t) x.ext
  change cobd f s = 0 ∨ cobd f s = cobd x.ext s
  let M := misses G s z
  by_cases hlo : M.card ≤ 1
  · right
    simp only [cobd_eq_sum]
    apply sum_congr rfl
    intro u _
    have hv := (erase_visible hs z u).mpr ((card_le_card (erase_subset u M)).trans hlo)
    simp [f, project, hv]
  left
  by_cases htwo : M.card = 2
  · obtain ⟨a, b, hab, hM⟩ := card_eq_two.mp htwo
    have haM : a ∈ M := by simp [hM]
    have hbM : b ∈ M := by simp [hM]
    obtain ⟨has, hza⟩ := mem_filter.mp haM
    obtain ⟨hbs, hzb⟩ := mem_filter.mp hbM
    let g := s \ M
    have hga : a ∉ g := fun h => (mem_sdiff.mp h).2 haM
    have hgb : b ∉ g := fun h => (mem_sdiff.mp h).2 hbM
    have hrep : insert a (insert b g) = s := by
      ext v
      simp only [g, mem_insert, mem_sdiff]
      constructor
      · rintro (rfl | rfl | h)
        exacts [has, hbs, h.1]
      · intro hv
        by_cases hm : v ∈ M
        · rw [hM, mem_insert, mem_singleton] at hm
          exact hm.imp_right Or.inl
        · exact Or.inr (Or.inr ⟨hv, hm⟩)
    have hzg : z ∈ common G g := common_of_misses_subset (Subset.rfl : misses G s z ⊆ M)
    have hag : a ∈ common G g := mem_common.mpr fun v hv =>
      hs _ has _ (mem_sdiff.mp hv).1 (fun h => hga (h ▸ hv))
    have hbg : b ∈ common G g := mem_common.mpr fun v hv =>
      hs _ hbs _ (mem_sdiff.mp hv).1 (fun h => hgb (h ▸ hv))
    have hcg : Clique G g := fun _ hc _ hd => hs _ (mem_sdiff.mp hc).1 _ (mem_sdiff.mp hd).1
    have heq := (partner hp he hcg hzg hbg hzb).symm.trans (partner hp he hcg hzg hag hza)
    have hvis (u : Fin n) (hu : u ∈ M) : z ∈ visible G (s.erase u) := by
      apply (erase_visible hs z u).mpr
      change (M.erase u).card ≤ 1
      rw [card_erase_of_mem hu, htwo]
    have hwo (u) (hu : u ∈ g) : f (s.erase u) = 0 := by
      have hne : z ∉ visible G (s.erase u) := by
        rw [erase_visible hs z u]
        change ¬ (M.erase u).card ≤ 1
        rwa [erase_eq_of_notMem (mem_sdiff.mp hu).2]
      simp [f, project, hne]
    have e1 : s.erase a = insert b g := by
      rw [← hrep, erase_insert (by simp [hab, hga])]
    have e2 : s.erase b = insert a g := by
      rw [← hrep, insert_comm a b, erase_insert (by simp [hab.symm, hgb])]
    have hv1 := e1 ▸ hvis a haM
    have hv2 := e2 ▸ hvis b hbM
    rw [← hrep, pair_facet_sum f hab hga hgb (fun u hu => hrep ▸ hwo u hu)]
    simp only [f, project, ite_eq_left hv1, ite_eq_left hv2]
    rw [paired_signs x.ext hab hga hgb, heq, sub_self, mul_zero]
  · rw [cobd_eq_sum]
    apply sum_eq_zero
    intro u _
    have hne : z ∉ visible G (s.erase u) := by
      rw [erase_visible hs z u]
      change ¬ (M.erase u).card ≤ 1
      by_cases hu : u ∈ M
      · rw [card_erase_of_mem hu]; omega
      · rwa [erase_eq_of_notMem hu]
    simp [f, project, hne]

theorem mixed_gram {k : ℕ} (F : Finset (Face n (k+1))) (x y : Chain n k) :
    y ⬝ᵥ (upLaplacianMat n k F *ᵥ x) = ∑ s ∈ F, coface y s * coface x s := by
  unfold dotProduct
  simp_rw [pointwise_gram, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [← vVec_dot σ y, sum_mul]
  exact sum_congr rfl fun i _ => by ring

/-- Lemma 3.1. The eigen-equation holds on every ambient coordinate. -/
theorem u_restriction {x : Chain n (j+1)} (hp : 0 < lambdaUp G j)
    (he : Eigen G (j+1) (lambdaUp G j) x) (z : Fin n) :
    Eigen G (j+1) (lambdaUp G j) (restrictU G z x) := by
  let y := restrictU G z x
  have hxy : y ⬝ᵥ x = y ⬝ᵥ y := by
    apply sum_congr rfl
    intro i _
    change (if z ∈ U_set G i then x i else 0) * x i = _
    by_cases h : z ∈ U_set G i <;> simp [y, restrictU, maskVec, h]
  have H := mixed_gram (cliqueFaces G (j+1+1)) x y
  rw [he, dotProduct_smul, smul_eq_mul, hxy, dotProduct_self_eq_normSq] at H
  apply eigen_of_quad G (lambda_step G j)
  rw [H]
  apply sum_congr rfl
  intro σ hσ
  have h := restrict_coface hp he z ((mem_cliqueFaces G σ).mp hσ)
  change cobd (project _ x.ext) σ.1 = 0 ∨ cobd (project _ x.ext) σ.1 = cobd x.ext σ.1 at h
  rw [← restrictU_ext, cobd_ext_eq_coface, cobd_ext_eq_coface] at h
  rcases h with hh | hh
  · change coface y σ ^ 2 = coface y σ * _
    change coface y σ = 0 at hh
    simp [hh]
  · change coface y σ ^ 2 = coface y σ * _
    change coface y σ = _ at hh
    rw [hh, sq]

end HodgeAllK
