import HodgeAllK.Restriction

open Finset Matrix HodgeMonotonicity
namespace HodgeAllK

variable {n k j : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

noncomputable def support {α : Type*} [Fintype α] (x : α → ℝ) := univ.filter fun i => x i ≠ 0

@[simp] theorem mem_support {α : Type*} [Fintype α] {x : α → ℝ} {i} : i ∈ support x ↔ x i ≠ 0 := by
  simp [support]

def Elementary (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) (m : ℝ) (x : Chain n k) :=
  x ≠ 0 ∧ Eigen G k m x ∧ ∀ y, y ≠ 0 → Eigen G k m y → support y ⊆ support x → support x ⊆ support y

/-- Minimise the support subject to preserving one prescribed nonzero coordinate.
Elimination at a second coordinate upgrades this to minimality in the entire eigenspace. -/
theorem elementary_at {m : ℝ} {x : Chain n k} (he : Eigen G k m x) {τ : Face n k} (hτ : x τ ≠ 0) :
    ∃ e, Elementary G k m e ∧ support e ⊆ support x ∧ e τ ≠ 0 := by
  classical
  let P := fun d : ℕ => ∃ y : Chain n k, Eigen G k m y ∧ support y ⊆ support x ∧ y τ ≠ 0 ∧ (support y).card = d
  have hP : ∃ d, P d := ⟨_, x, he, Subset.rfl, hτ, rfl⟩
  obtain ⟨e, hee, hex, het, hcard⟩ := Nat.find_spec hP
  have hmin (z : Chain n k) (hez : Eigen G k m z) (htz : z τ ≠ 0) (hze : support z ⊆ support e) :
      support e ⊆ support z := by
    have hle := Nat.find_min' hP (show P (support z).card from ⟨z, hez, hze.trans hex, htz, rfl⟩)
    exact (eq_of_subset_of_card_le hze (hcard ▸ hle)).symm.subset
  refine ⟨e, ⟨fun h => het (congrFun h τ), hee, ?_⟩, hex, het⟩
  intro y hy hey hye
  by_cases hyt : y τ ≠ 0
  · exact hmin y hey hyt hye
  push Not at hyt
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by simpa [funext_iff] using hy
  let c := e i / y i
  let z := e - c • y
  have hz (v) : z v = e v - c * y v := rfl
  have hez : Eigen G k m z := by
    unfold Eigen at *
    simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, hee, hey, smul_sub, smul_comm c m]
  have hzt : z τ ≠ 0 := by simpa [hz, hyt] using het
  have hze : support z ⊆ support e := by
    intro v hv
    rw [mem_support] at hv ⊢
    intro hev
    have hyv : y v = 0 := by_contra (fun h => (mem_support.mp (hye (mem_support.mpr h))) hev)
    exact hv (by simp [hz, hev, hyv])
  have hzi := (hmin z hez hzt hze) (hye (mem_support.mpr hi))
  exact False.elim ((mem_support.mp hzi) (by simp [hz, c, div_mul_cancel₀ _ hi]))

theorem elementary_exists {m : ℝ} {x : Chain n k} (hx : x ≠ 0) (he : Eigen G k m x) :
    ∃ e, Elementary G k m e := by
  obtain ⟨τ, hτ⟩ : ∃ τ, x τ ≠ 0 := by simpa [funext_iff] using hx
  obtain ⟨e, ee, _⟩ := elementary_at he hτ
  exact ⟨e, ee⟩

theorem u_constancy {x : Chain n (j+1)} (hp : 0 < lambdaUp G j)
    (el : Elementary G (j+1) (lambdaUp G j) x) {τ σ : Face n (j+1)}
    (ht : x τ ≠ 0) (hs : x σ ≠ 0) : U_set G τ = U_set G σ := by
  have one (a b : Face n (j+1)) (ha : x a ≠ 0) (hb : x b ≠ 0) : U_set G a ⊆ U_set G b := by
    intro z hza
    let y := restrictU G z x
    have ey := u_restriction hp el.2.1 z
    have hya : y a ≠ 0 := by simpa [y, restrictU, maskVec, hza] using ha
    have hsub : support y ⊆ support x := by
      intro i hi
      exact mem_support.mpr fun hz => (mem_support.mp hi) (by simp [y, restrictU, maskVec, hz])
    have hyb := mem_support.mp ((el.2.2 y (fun h => hya (congrFun h a)) ey hsub) (mem_support.mpr hb))
    by_contra hn
    exact hyb (by simp [y, restrictU, maskVec, hn])
  exact Subset.antisymm (one _ _ ht hs) (one _ _ hs ht)

theorem raw_u_constancy {x : Chain n (j+1)} (hp : 0 < lambdaUp G j)
    (el : Elementary G (j+1) (lambdaUp G j) x) {s t} (hs : x.ext s ≠ 0) (ht : x.ext t ≠ 0) :
    visible G s = visible G t := by
  have cs : s.card = j+1+1 := by_contra fun h => hs (x.hom _ h)
  have ct : t.card = j+1+1 := by_contra fun h => ht (x.hom _ h)
  exact u_constancy hp el (τ := ⟨s, cs⟩) (σ := ⟨t, ct⟩)
    (by rwa [← Chain.ext_face x ⟨s, cs⟩]) (by rwa [← Chain.ext_face x ⟨t, ct⟩])

noncomputable def J (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (f : Ext n) (s : Finset (Fin n)) :=
  common G s \ vertexSupport f

theorem apex_visible {x : Chain n (j+1)} (hp : 0 < lambdaUp G j)
    (he : Eigen G (j+1) (lambdaUp G j) x) {w z : Fin n} {s : Finset (Fin n)}
    (hs : contr w x.ext s ≠ 0) (hz : z ∉ vertexSupport (contr w x.ext)) :
    z ∈ common G s ↔ z ∈ visible G (insert w s) := by
  obtain ⟨hw, hx⟩ := contr_support.mp hs
  rw [clique_visible (clique_of_support hp.ne' he hx)]
  have heq : misses G (insert w s) z = if ¬ G.Adj z w then insert w (misses G s z) else misses G s z :=
    filter_insert ..
  have hwm : w ∉ misses G s z := fun h => hw (mem_filter.mp h).1
  rw [← common_of_no_miss, heq]
  by_cases ha : G.Adj z w
  · simp only [ha, not_true_eq_false, ↓reduceIte]
    refine ⟨fun h => by simp [h], fun h => card_eq_zero.mp ?_⟩
    have := no_near_miss hp he ha.symm hz hs
    omega
  · simp [ha, card_insert_of_notMem hwm]

theorem j_constancy {x : Chain n (j+1)} (hp : 0 < lambdaUp G j)
    (el : Elementary G (j+1) (lambdaUp G j) x) (w : Fin n) {s t}
    (hs : contr w x.ext s ≠ 0) (ht : contr w x.ext t ≠ 0) :
    J G (contr w x.ext) s = J G (contr w x.ext) t := by
  ext z
  by_cases hz : z ∈ vertexSupport (contr w x.ext)
  · simp [J, hz]
  · simp only [J, mem_sdiff, hz, not_false_eq_true, and_true]
    rw [apex_visible hp el.2.1 hs hz, apex_visible hp el.2.1 ht hz,
      raw_u_constancy hp el (contr_support.mp hs).2 (contr_support.mp ht).2]

end HodgeAllK
