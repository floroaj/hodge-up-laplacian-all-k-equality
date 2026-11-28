import HodgeAllK.Local

open Finset Matrix HodgeMonotonicity
namespace HodgeAllK

variable {n j : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem common_of_no_miss {s : Finset (Fin n)} {u} : misses G s u = ∅ ↔ u ∈ common G s := by
  simp [misses, filter_eq_empty_iff, mem_common]

theorem mem_visible {s : Finset (Fin n)} {u} : u ∈ visible G s ↔ u ∈ s ∨ (misses G s u).card ≤ 1 := by
  simp [visible]

theorem common_of_misses_subset {s t : Finset (Fin n)} {u : Fin n}
    (h : misses G s u ⊆ t) : u ∈ common G (s \ t) := by
  apply mem_common.mpr
  intro v hv
  by_contra hn
  exact (mem_sdiff.mp hv).2 (h (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, hn⟩))

theorem nonclique_contribution {x : Chain n (j+1)} (hp : 0 < lambdaUp G j)
    (he : Eigen G (j+1) (lambdaUp G j) x) {s : Finset (Fin n)} (hs : Clique G s) (u : Fin n) :
    contr u (cobd x.ext) s - contr u (project (Clique G) (cobd x.ext)) s =
      if u ∈ visible G s then 0 else x.ext s := by
  by_cases hu : u ∈ s
  · simp [contr_apply, hu, mem_visible.mpr (Or.inl hu)]
  simp only [contr_apply, ite_eq_right hu, project]
  by_cases hc : u ∈ common G s
  · have hz := common_of_no_miss.mpr hc
    have hv := mem_visible.mpr (Or.inr (show (misses G s u).card ≤ 1 by simp [hz]))
    have hcl : Clique G (insert u s) := (clique_insert hu).mpr ⟨hs, hc⟩
    rw [ite_eq_left hcl, ite_eq_left hv, sub_self]
  have hnc : ¬ Clique G (insert u s) := fun h => hc ((clique_insert hu).mp h).2
  rw [ite_eq_right hnc, mul_zero, sub_zero]
  by_cases hv : u ∈ visible G s
  · rw [ite_eq_left hv]
    have h1 : (misses G s u).card = 1 := by
      have hle := (mem_visible.mp hv).resolve_left hu
      have hne : (misses G s u).card ≠ 0 := fun h => hc (common_of_no_miss.mp (card_eq_zero.mp h))
      omega
    obtain ⟨a, ha⟩ := card_eq_one.mp h1
    have ham : a ∈ misses G s u := by simp [ha]
    obtain ⟨has, hna⟩ := mem_filter.mp ham
    have hg : Clique G (s.erase a) := fun _ hb _ hc => hs _ (mem_of_mem_erase hb) _ (mem_of_mem_erase hc)
    have hga : a ∈ common G (s.erase a) := mem_common.mpr fun b hb =>
      hs _ has _ (mem_of_mem_erase hb) (mem_erase.mp hb).1.symm
    have hgu : u ∈ common G (s.erase a) := by
      simpa only [sdiff_singleton_eq_erase] using common_of_misses_subset ha.subset
    have hzero := single_nonedge hp he hg hgu hga (ne_of_mem_of_not_mem has hu).symm hna
    rw [insert_erase has] at hzero
    rw [hzero, mul_zero]
  · rw [ite_eq_right hv, cobd_eq_sum, sum_insert hu, erase_insert hu]
    have hh (a) (ha : a ∈ s) : x.ext ((insert u s).erase a) = 0 := by
      by_contra h
      have cl := clique_of_support hp.ne' he h
      apply hv
      apply mem_visible.mpr ∘ Or.inr
      apply card_le_one.mpr
      have only (b) (hb : b ∈ misses G s u) : b = a := by
        by_contra hba
        have huu : u ∈ (insert u s).erase a := mem_erase.mpr ⟨(ne_of_mem_of_not_mem ha hu).symm, mem_insert_self ..⟩
        have hbb : b ∈ (insert u s).erase a := mem_erase.mpr ⟨hba, mem_insert_of_mem (mem_filter.mp hb).1⟩
        exact (mem_filter.mp hb).2 (cl u huu b hbb (ne_of_mem_of_not_mem (mem_filter.mp hb).1 hu).symm)
      exact fun b hb c hc => (only b hb).trans (only c hc).symm
    rw [sum_eq_zero (fun a ha => by rw [hh a ha, mul_zero]), add_zero, ← mul_assoc,
      insertSign_mul_self, one_mul]

/-- Theorem 7.2, coordinatewise on any equality witness. -/
theorem support_card {x : Chain n (j+1)} (hp : 0 < lambdaUp G j)
    (he : Eigen G (j+1) (lambdaUp G j) x) (τ : Face n (j+1)) (hτ : x τ ≠ 0) :
    ((U_set G τ).card : ℝ) = lambdaUp G j := by
  have hx : x.ext τ.1 ≠ 0 := by rwa [Chain.ext_face]
  have ht := clique_of_support hp.ne' he hx
  have hb := (witness_characterization G hp he).2.1
  rw [downQuad_eq, nsq_eq_zero_iff] at hb
  have hh := hodge_op x.ext τ.1
  have hz : cobd (0 : Ext n) τ.1 = 0 := by simp [cobd_eq_sum]
  rw [hb, hz, add_zero] at hh
  have hsum := Finset.sum_congr (s₁ := univ) rfl
    (fun u _ => nonclique_contribution hp he ht u)
  rw [sum_sub_distrib] at hsum
  change bd (cobd x.ext) τ.1 - bd (project (Clique G) (cobd x.ext)) τ.1 =
    ∑ u, (if u ∈ visible G τ.1 then 0 else x.ext τ.1) at hsum
  rw [hh, eq_ext_eigen G he] at hsum
  have hcount : ∑ u, (if u ∈ visible G τ.1 then 0 else x.ext τ.1) =
      ((n : ℝ) - ((U_set G τ).card : ℝ)) * x.ext τ.1 := by
    have ht (u : Fin n) : (if u ∈ visible G τ.1 then 0 else x.ext τ.1) =
        (if u ∈ (visible G τ.1)ᶜ then x.ext τ.1 else 0) := by by_cases h : u ∈ visible G τ.1 <;> simp [h]
    simp only [ht, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ (visible G τ.1))]
    rfl
  rw [hcount] at hsum
  exact (mul_left_inj' hx).mp (by linarith : ((U_set G τ).card : ℝ) * x.ext τ.1 =
    lambdaUp G j * x.ext τ.1)

theorem integrality (h : lambdaUp G (j+1) = lambdaUp G j) (hp : 0 < lambdaUp G j) :
    ∃ t : ℕ, 0 < t ∧ lambdaUp G j = (t : ℝ) := by
  obtain ⟨x, hx, he⟩ := eigen_exists G (h ▸ hp : 0 < lambdaUp G (j+1))
  rw [h] at he
  obtain ⟨τ, hτ⟩ : ∃ τ, x τ ≠ 0 := by simpa [funext_iff] using hx
  have hc := support_card hp he τ hτ
  refine ⟨_, ?_, hc.symm⟩
  exact_mod_cast (hc.symm ▸ hp : 0 < ((U_set G τ).card : ℝ))

end HodgeAllK
