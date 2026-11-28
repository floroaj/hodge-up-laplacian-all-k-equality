module
public import Mathlib

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# Largest eigenvalue of a Hermitian matrix and its Rayleigh characterisation
-/

open Matrix Finset

namespace HodgeMonotonicity

open scoped Classical in
/-- Largest eigenvalue of a real Hermitian matrix (`0` for the empty index type). -/
noncomputable def maxEig {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℝ}
    (hA : A.IsHermitian) : ℝ :=
  if h : Nonempty α then
    Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr h) hA.eigenvalues
  else 0

section
variable {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℝ}

lemma eigenvalue_le_maxEig (hA : A.IsHermitian) (i : α) : hA.eigenvalues i ≤ maxEig hA := by
  have h : Nonempty α := ⟨i⟩
  unfold maxEig
  rw [dif_pos h]
  exact Finset.le_sup' _ (Finset.mem_univ i)

lemma maxEig_le_of_forall (hA : A.IsHermitian) {μ : ℝ} (hμ : 0 ≤ μ)
    (h : ∀ i, hA.eigenvalues i ≤ μ) : maxEig hA ≤ μ := by
  unfold maxEig
  split_ifs with hne
  · exact Finset.sup'_le _ _ fun i _ => h i
  · exact hμ

lemma maxEig_nonneg (hP : A.PosSemidef) (hA : A.IsHermitian) : 0 ≤ maxEig hA := by
  unfold maxEig
  split_ifs with hne
  · obtain ⟨i⟩ := hne
    exact le_trans (hP.eigenvalues_nonneg i) (Finset.le_sup' _ (Finset.mem_univ i))
  · exact le_rfl

lemma eigenvector_dot (hA : A.IsHermitian) (i : α) :
    (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis i).ofLp = 1 := by
  have h := (hA.eigenvectorBasis.orthonormal).1 i
  have h2 : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at h2
  simpa [dotProduct, sq] using h2

/-- Rayleigh quotient of an eigenvector equals the eigenvalue. -/
lemma eigenvalue_eq_quad (hA : A.IsHermitian) (i : α) :
    hA.eigenvalues i = (hA.eigenvectorBasis i).ofLp ⬝ᵥ (A *ᵥ (hA.eigenvectorBasis i).ofLp) := by
  rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, eigenvector_dot, smul_eq_mul, mul_one]

lemma maxEig_le_of_quad (hA : A.IsHermitian) {μ : ℝ} (hμ : 0 ≤ μ)
    (h : ∀ x : α → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ μ * (x ⬝ᵥ x)) : maxEig hA ≤ μ := by
  refine maxEig_le_of_forall hA hμ fun i => ?_
  rw [eigenvalue_eq_quad hA i]
  have := h (hA.eigenvectorBasis i).ofLp
  rwa [eigenvector_dot, mul_one] at this

/-- If all eigenvalues are `≤ μ` the quadratic form is `≤ μ ‖x‖²`. -/
lemma quad_le_of_maxEig_le (hA : A.IsHermitian) {μ : ℝ} (hle : maxEig hA ≤ μ)
    (x : α → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ μ * (x ⬝ᵥ x) := by
  classical
  set B : Matrix α α ℝ := μ • (1 : Matrix α α ℝ) - A with hBdef
  have hB : B.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hBdef, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hA.eq, star_trivial]
  have hPSD : B.PosSemidef := by
    rw [hB.posSemidef_iff_eigenvalues_nonneg]
    intro i
    set β := hB.eigenvalues i with hβ
    set u := (hB.eigenvectorBasis i).ofLp with hu
    have hBu : B *ᵥ u = β • u := hB.mulVec_eigenvectorBasis i
    have hu0 : u ≠ 0 := by
      intro h0
      have := eigenvector_dot hB i
      rw [← hu, h0] at this; simp at this
    have hAu : A *ᵥ u = (μ - β) • u := by
      have : B *ᵥ u = μ • u - A *ᵥ u := by
        rw [hBdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [this] at hBu
      rw [sub_smul]; rw [← hBu]; abel
    have hmem : (μ - β) ∈ spectrum ℝ A := by
      rw [spectrum.mem_iff]
      intro hunit
      have hdet : ((algebraMap ℝ (Matrix α α ℝ)) (μ - β) - A).det ≠ 0 := by
        have := (Matrix.isUnit_iff_isUnit_det _).mp hunit
        exact this.ne_zero
      apply hdet
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨u, hu0, ?_⟩
      rw [Matrix.sub_mulVec, hAu, Matrix.algebraMap_eq_diagonal]
      ext j
      simp [Matrix.mulVec_diagonal]
    rw [hA.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨i', hi'⟩ := hmem
    have := le_trans (eigenvalue_le_maxEig hA i') hle
    simp only [Pi.zero_apply]
    linarith
  have := hPSD.dotProduct_mulVec_nonneg x
  rw [hBdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul] at this
  simp only [star_trivial, smul_eq_mul] at this
  linarith

/-- **Rayleigh characterisation of `maxEig` for PSD matrices.** -/
theorem maxEig_le_iff (hP : A.PosSemidef) (hA : A.IsHermitian) (μ : ℝ) :
    maxEig hA ≤ μ ↔ 0 ≤ μ ∧ ∀ x : α → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ μ * (x ⬝ᵥ x) := by
  constructor
  · intro h
    exact ⟨le_trans (maxEig_nonneg hP hA) h, quad_le_of_maxEig_le hA h⟩
  · rintro ⟨h0, h⟩
    exact maxEig_le_of_quad hA h0 h

/-- Two PSD matrices with the same Rayleigh bounds have the same `maxEig`. -/
theorem maxEig_eq_of_rayleigh {β : Type*} [Fintype β] [DecidableEq β] {B : Matrix β β ℝ}
    (hPA : A.PosSemidef) (hA : A.IsHermitian) (hPB : B.PosSemidef) (hB : B.IsHermitian)
    (h : ∀ μ : ℝ, 0 ≤ μ →
      ((∀ x : α → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ μ * (x ⬝ᵥ x)) ↔
        (∀ y : β → ℝ, y ⬝ᵥ (B *ᵥ y) ≤ μ * (y ⬝ᵥ y)))) :
    maxEig hA = maxEig hB := by
  apply le_antisymm
  · rw [maxEig_le_iff hPA hA]
    refine ⟨maxEig_nonneg hPB hB, (h _ (maxEig_nonneg hPB hB)).mpr ?_⟩
    exact quad_le_of_maxEig_le hB le_rfl
  · rw [maxEig_le_iff hPB hB]
    refine ⟨maxEig_nonneg hPA hA, (h _ (maxEig_nonneg hPA hA)).mp ?_⟩
    exact quad_le_of_maxEig_le hA le_rfl

end

/-! ### Principal submatrices -/

section Sub
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma sum_sub_of_zero (s : Finset α) (f : α → ℝ)
    (hf : ∀ i, i ∉ s → f i = 0) : ∑ i, f i = ∑ i : s, f i.1 := by
  rw [Finset.sum_coe_sort s f]
  symm
  exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hf i hi

/-- Quadratic form of a matrix vanishing outside `s × s` equals that of the principal block. -/
lemma quad_sub_eq (s : Finset α) (B : Matrix α α ℝ)
    (hB : ∀ i j, ¬ (i ∈ s ∧ j ∈ s) → B i j = 0) (x : α → ℝ) :
    x ⬝ᵥ (B *ᵥ x) =
      (fun i : s => x i.1) ⬝ᵥ
        ((B.submatrix (Subtype.val : s → α) Subtype.val) *ᵥ (fun i : s => x i.1)) := by
  have e1 : ∀ {γ : Type _} [Fintype γ] (M : Matrix γ γ ℝ) (v : γ → ℝ),
      v ⬝ᵥ (M *ᵥ v) = ∑ i, v i * ∑ j, M i j * v j := fun M v => rfl
  rw [e1, e1]
  rw [sum_sub_of_zero s (fun i => x i * ∑ j, B i j * x j)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [sum_sub_of_zero s (fun j => B i.1 j * x j)]
    · rfl
    · intro j hj; rw [hB _ _ (fun h => hj h.2)]; ring
  · intro i hi
    have : ∀ j, B i j * x j = 0 := fun j => by rw [hB _ _ (fun h => hi h.1)]; ring
    simp [this]

lemma dot_sub_le (s : Finset α) (x : α → ℝ) :
    (fun i : s => x i.1) ⬝ᵥ (fun i : s => x i.1) ≤ x ⬝ᵥ x := by
  unfold dotProduct
  have h : ∑ i : s, x i.1 * x i.1 = ∑ i ∈ s, x i * x i :=
    Finset.sum_coe_sort s (fun i => x i * x i)
  rw [h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun i _ _ => mul_self_nonneg _)

/-- Extension by zero. -/
noncomputable def extendZero (s : Finset α) (y : s → ℝ) : α → ℝ :=
  fun i => if h : i ∈ s then y ⟨i, h⟩ else 0

lemma extendZero_dot (s : Finset α) (y : s → ℝ) :
    extendZero s y ⬝ᵥ extendZero s y = y ⬝ᵥ y := by
  unfold dotProduct
  rw [sum_sub_of_zero s (fun i => extendZero s y i * extendZero s y i)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [extendZero, i.2]
  · intro i hi; simp [extendZero, hi]

lemma maxEig_submatrix_eq (s : Finset α) (B : Matrix α α ℝ)
    (hP : B.PosSemidef) (hB : ∀ i j, ¬ (i ∈ s ∧ j ∈ s) → B i j = 0)
    (hA : B.IsHermitian)
    (hS : (B.submatrix (Subtype.val : s → α) Subtype.val).IsHermitian) :
    maxEig hS = maxEig hA := by
  refine maxEig_eq_of_rayleigh (hP.submatrix _) hS hP hA fun μ hμ => ?_
  constructor
  · intro h x
    rw [quad_sub_eq s B hB x]
    exact le_trans (h _) (mul_le_mul_of_nonneg_left (dot_sub_le s x) hμ)
  · intro h y
    have := h (extendZero s y)
    rw [quad_sub_eq s B hB, extendZero_dot] at this
    have e : (fun i : s => extendZero s y i.1) = y := by
      funext i; simp [extendZero, i.2]
    rwa [e] at this

end Sub

end HodgeMonotonicity
