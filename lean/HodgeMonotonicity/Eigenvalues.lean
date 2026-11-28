import HodgeMonotonicity.MainTheorem
import HodgeMonotonicity.RawHodge
import HodgeMonotonicity.Matrices

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# Spectral consequences

* `maxEig_upLaplacianMat_le` : `λ_max(L_k^up(G_{k+1})) ≤ λ_max(L_{k-1}^up(G_k))`.
* `maxEig_subcomplex_upLaplacian_eq` : ambient and subcomplex-restricted up-Laplacians have the
  same `maxEig`.
* `maxEig_hodgeLaplacianMat_eq` : `λ_max(L_k(G)) = λ_max(L_{k-1}^up(G_k))` (ambient and subcomplex).
-/

open Finset Matrix

namespace HodgeMonotonicity

variable {n : ℕ}

/-- Hodge bound for chains supported on `Gk`. -/
theorem typed_hodge_le (n m : ℕ) (Gk : Finset (Face n (m + 1)))
    (Gk1 : Finset (Face n (m + 1 + 1))) (hdc : DownClosed Gk Gk1) {μ : ℝ} (hμ : 0 ≤ μ)
    (H : ∀ y : Chain n m, upQuad n m Gk y ≤ μ * normSq y)
    (x : Chain n (m + 1)) (hxG : ∀ f, f ∉ Gk → x f = 0) :
    upQuad n (m + 1) Gk1 x + downQuad n (m + 1) x ≤ μ * normSq x := by
  have H' : ∀ y : Ext n, Hom (m + 1) y →
      ∑ τ ∈ Gk.image (Subtype.val : Face n (m + 1) → Finset (Fin n)), (cobd y τ) ^ 2
        ≤ μ * nsq y := by
    intro y hy
    have h1 := H (fun s : Face n m => y s.1)
    rwa [upQuad_eq_image, normSq_eq_nsq, Chain.ext_eq_of_hom hy] at h1
  have hxS : ∀ s, s ∉ Gk.image (Subtype.val : Face n (m + 1) → Finset (Fin n)) →
      x.ext s = 0 := by
    intro s hs
    by_cases h : s.card = m + 1 + 1
    · have : (⟨s, h⟩ : Face n (m + 1)) ∉ Gk := fun hm => hs ((mem_image_val_iff Gk ⟨s, h⟩).mpr hm)
      simp [Chain.ext, h, hxG _ this]
    · simp [Chain.ext, h]
  have := raw_hodge (e := m + 1) _ (Gk1.image Subtype.val) (downClosed_raw hdc) hμ H' x.ext
    x.hom hxS
  rw [upQuad_eq_image, downQuad_eq, normSq_eq_nsq]
  exact this

/-- Converse direction. -/
theorem typed_hodge_converse (n m : ℕ) (Gk : Finset (Face n (m + 1)))
    (Gk1 : Finset (Face n (m + 1 + 1))) {μ : ℝ} (hμ : 0 ≤ μ)
    (Hh : ∀ x : Chain n (m + 1), (∀ f, f ∉ Gk → x f = 0) →
      upQuad n (m + 1) Gk1 x + downQuad n (m + 1) x ≤ μ * normSq x)
    (y : Chain n m) : upQuad n m Gk y ≤ μ * normSq y := by
  have Hh' : ∀ x : Ext n, Hom (m + 1 + 1) x →
      (∀ s, s ∉ Gk.image (Subtype.val : Face n (m + 1) → Finset (Fin n)) → x s = 0) →
      ∑ σ ∈ Gk1.image (Subtype.val : Face n (m + 1 + 1) → Finset (Fin n)), (cobd x σ) ^ 2
        + nsq (bd x) ≤ μ * nsq x := by
    intro x hx hxS
    have := Hh (fun s : Face n (m + 1) => x s.1) (fun f hf => hxS _ (fun h => hf
      ((mem_image_val_iff Gk f).mp h)))
    rwa [upQuad_eq_image, downQuad_eq, normSq_eq_nsq, Chain.ext_eq_of_hom hx] at this
  have := raw_hodge_converse (e := m + 1) _ (Gk1.image Subtype.val) hμ Hh' y.ext y.hom
  rw [upQuad_eq_image, normSq_eq_nsq]
  exact this

/-! ### The monotonicity theorem for `maxEig` -/

/-- **Main spectral theorem (Conjecture 1.1, first part).**  For every `n`, `m`, every
downward-closed pair `(G_k, G_{k+1})` (`k = m + 1`):
`λ_max(L_k^up(G_{k+1})) ≤ λ_max(L_{k-1}^up(G_k))`. -/
theorem maxEig_upLaplacianMat_le (n m : ℕ) (Gk : Finset (Face n (m + 1)))
    (Gk1 : Finset (Face n (m + 1 + 1))) (hdc : DownClosed Gk Gk1) :
    maxEig (isHermitian_upLaplacianMat n (m + 1) Gk1) ≤
      maxEig (isHermitian_upLaplacianMat n m Gk) := by
  rw [maxEig_le_iff (posSemidef_upLaplacianMat n (m + 1) Gk1) _]
  refine ⟨maxEig_nonneg (posSemidef_upLaplacianMat n m Gk) _, fun x => ?_⟩
  rw [upLaplacianMat_quad, dotProduct_self_eq_normSq]
  refine upQuad_le_of_pred n m Gk Gk1 hdc _ (fun y => ?_) x
  have := quad_le_of_maxEig_le (isHermitian_upLaplacianMat n m Gk) le_rfl y
  rwa [upLaplacianMat_quad, dotProduct_self_eq_normSq] at this

/-- The vector `v_σ` vanishes off the facets of `σ`. -/
lemma vVec_eq_zero_of_not_mem {j : ℕ} {Gk : Finset (Face n j)}
    {Gk1 : Finset (Face n (j + 1))} (hdc : DownClosed Gk Gk1)
    {σ : Face n (j + 1)} (hσ : σ ∈ Gk1) {τ : Face n j} (hτ : τ ∉ Gk) :
    vVec σ τ = 0 := by
  rw [vVec_eq]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases h : insert v τ.1 = σ.1
  · exfalso
    exact hτ (hdc σ hσ τ (by rw [← h]; exact Finset.subset_insert _ _))
  · simp [h]

lemma upLaplacianMat_eq_zero_off {j : ℕ} {Gk : Finset (Face n j)}
    {Gk1 : Finset (Face n (j + 1))} (hdc : DownClosed Gk Gk1) (τ τ' : Face n j)
    (h : ¬ (τ ∈ Gk ∧ τ' ∈ Gk)) : upLaplacianMat n j Gk1 τ τ' = 0 := by
  unfold upLaplacianMat
  simp only [Matrix.of_apply]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  by_cases hτ : τ ∈ Gk
  · have hτ' : τ' ∉ Gk := fun h' => h ⟨hτ, h'⟩
    rw [vVec_eq_zero_of_not_mem hdc hσ hτ', mul_zero]
  · rw [vVec_eq_zero_of_not_mem hdc hσ hτ, zero_mul]

/-- Subcomplex up-Laplacian `L_j^up(G_{j+1})` on `C_j(G_j)` (any level `j`, including `j = 0`). -/
noncomputable def upLaplacianSub (n j : ℕ) (Gk : Finset (Face n j))
    (Gk1 : Finset (Face n (j + 1))) : Matrix Gk Gk ℝ :=
  (upLaplacianMat n j Gk1).submatrix (Subtype.val : Gk → Face n j) Subtype.val

lemma posSemidef_upLaplacianSub (n j : ℕ) (Gk : Finset (Face n j))
    (Gk1 : Finset (Face n (j + 1))) : (upLaplacianSub n j Gk Gk1).PosSemidef :=
  (posSemidef_upLaplacianMat n j Gk1).submatrix _

/-- **Ambient vs. subcomplex.**  The up-Laplacian `L_k^up(G_{k+1})` restricted to the subcomplex
chain space `C_k(G_k)` has the same `maxEig` as the ambient one on all `k`-faces. -/
theorem maxEig_subcomplex_upLaplacian_eq (n j : ℕ) (Gk : Finset (Face n j))
    (Gk1 : Finset (Face n (j + 1))) (hdc : DownClosed Gk Gk1) :
    maxEig (posSemidef_upLaplacianSub n j Gk Gk1).isHermitian
      = maxEig (isHermitian_upLaplacianMat n j Gk1) :=
  maxEig_submatrix_eq Gk _ (posSemidef_upLaplacianMat n j Gk1)
    (fun τ τ' h => upLaplacianMat_eq_zero_off hdc τ τ' h) _ _

/-- **Hodge Laplacian.**  `λ_max(L_k(G)) = λ_max(L_{k-1}^up(G_k))` (`k = m + 1`), ambient version. -/
theorem maxEig_hodgeLaplacianMat_eq (n m : ℕ) (Gk : Finset (Face n (m + 1)))
    (Gk1 : Finset (Face n (m + 1 + 1))) (hdc : DownClosed Gk Gk1) :
    maxEig (isHermitian_hodgeLaplacianMat n m Gk Gk1)
      = maxEig (isHermitian_upLaplacianMat n m Gk) := by
  apply le_antisymm
  · rw [maxEig_le_iff (posSemidef_hodgeLaplacianMat n m Gk Gk1) _]
    refine ⟨maxEig_nonneg (posSemidef_upLaplacianMat n m Gk) _, fun x => ?_⟩
    rw [hodgeLaplacianMat_quad, dotProduct_self_eq_normSq]
    have hμ := maxEig_nonneg (posSemidef_upLaplacianMat n m Gk) (isHermitian_upLaplacianMat n m Gk)
    have h1 := typed_hodge_le n m Gk Gk1 hdc hμ (fun y => by
      have := quad_le_of_maxEig_le (isHermitian_upLaplacianMat n m Gk) le_rfl y
      rwa [upLaplacianMat_quad, dotProduct_self_eq_normSq] at this)
      (maskVec (· ∈ Gk) x) (fun f hf => by simp [maskVec, hf])
    refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hμ)
    rw [← dotProduct_self_eq_normSq, ← dotProduct_self_eq_normSq]
    unfold dotProduct maskVec
    exact Finset.sum_le_sum fun i _ => by
      by_cases h : i ∈ Gk <;> simp [h, mul_self_nonneg]
  · rw [maxEig_le_iff (posSemidef_upLaplacianMat n m Gk) _]
    have hμ := maxEig_nonneg (posSemidef_hodgeLaplacianMat n m Gk Gk1)
      (isHermitian_hodgeLaplacianMat n m Gk Gk1)
    refine ⟨hμ, fun y => ?_⟩
    rw [upLaplacianMat_quad, dotProduct_self_eq_normSq]
    refine typed_hodge_converse n m Gk Gk1 hμ (fun x hx => ?_) y
    have := quad_le_of_maxEig_le (isHermitian_hodgeLaplacianMat n m Gk Gk1) le_rfl x
    rw [hodgeLaplacianMat_quad, dotProduct_self_eq_normSq] at this
    have hmask : maskVec (· ∈ Gk) x = x := by
      funext f; by_cases h : f ∈ Gk <;> simp [maskVec, h, hx f]
    rwa [hmask] at this

lemma hodgeLaplacianSub_eq (n m : ℕ) (Gk : Finset (Face n (m + 1)))
    (Gk1 : Finset (Face n (m + 1 + 1))) :
    hodgeLaplacianSub n m Gk Gk1 =
      (hodgeLaplacianMat n m Gk Gk1).submatrix (Subtype.val : Gk → Face n (m + 1)) Subtype.val := by
  ext i j
  simp [hodgeLaplacianSub, hodgeLaplacianMat, maskMat, i.2, j.2]

/-- **Hodge Laplacian, subcomplex version.** -/
theorem maxEig_hodgeLaplacianSub_eq (n m : ℕ) (Gk : Finset (Face n (m + 1)))
    (Gk1 : Finset (Face n (m + 1 + 1))) (hdc : DownClosed Gk Gk1) :
    maxEig (isHermitian_hodgeLaplacianSub n m Gk Gk1)
      = maxEig (isHermitian_upLaplacianMat n m Gk) := by
  rw [← maxEig_hodgeLaplacianMat_eq n m Gk Gk1 hdc]
  have hS : ((hodgeLaplacianMat n m Gk Gk1).submatrix
      (Subtype.val : Gk → Face n (m + 1)) Subtype.val).IsHermitian := by
    rw [← hodgeLaplacianSub_eq]; exact isHermitian_hodgeLaplacianSub n m Gk Gk1
  have : maxEig (isHermitian_hodgeLaplacianSub n m Gk Gk1) = maxEig hS := by
    congr 1; simp [hodgeLaplacianSub_eq]
  rw [this]
  exact maxEig_submatrix_eq Gk _ (posSemidef_hodgeLaplacianMat n m Gk Gk1)
    (fun τ τ' h => by simp [hodgeLaplacianMat, maskMat, h]) _ _

/-- The `k ≥ 1` form of the main theorem: for `1 ≤ k`,
`λ_max(L_k^up(G_{k+1})) ≤ λ_max(L_{k-1}^up(G_k))`.  (Here `G_k : Finset (Face n (k-1+1))`, because
`Face n (k-1+1)` is not definitionally `Face n k` for a variable `k`.) -/
theorem maxEig_upLaplacianMat_le_of_one_le (n k : ℕ) (hk : 1 ≤ k)
    (Gk : Finset (Face n (k - 1 + 1))) (Gk1 : Finset (Face n (k + 1)))
    (hdc : DownClosed Gk Gk1) :
    maxEig (isHermitian_upLaplacianMat n k Gk1) ≤
      maxEig (isHermitian_upLaplacianMat n (k - 1) Gk) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact maxEig_upLaplacianMat_le n m Gk Gk1 hdc

/-- The `k ≥ 1` form of the Hodge-Laplacian equality (`k - 1 = m`):
`λ_max(L_k(G)) = λ_max(L_{k-1}^up(G_k))`. -/
theorem maxEig_hodgeLaplacianMat_eq_of_one_le (n k : ℕ) (_hk : 1 ≤ k)
    (Gk : Finset (Face n (k - 1 + 1))) (Gk1 : Finset (Face n (k - 1 + 1 + 1)))
    (hdc : DownClosed Gk Gk1) :
    maxEig (isHermitian_hodgeLaplacianMat n (k - 1) Gk Gk1)
      = maxEig (isHermitian_upLaplacianMat n (k - 1) Gk) :=
  maxEig_hodgeLaplacianMat_eq n (k - 1) Gk Gk1 hdc

end HodgeMonotonicity
