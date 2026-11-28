import HodgeMonotonicity.HodgeIdentity
import HodgeMonotonicity.MaxEig

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# Laplacian matrices

* `vVec σ τ = (∂ 1_σ)_τ` — the vector `v_σ`.
* `upLaplacianMat n j F = ∑_{σ ∈ F} v_σ v_σᵀ` on `Face n j` (the up-Laplacian `L_j^up(F)`).
* `downLaplacianMat n j = ∂ᵀ∂` on `Face n (j+1)` (the down-Laplacian `L_{j+1}^down`).
* `hodgeLaplacianMat n j Gk Gk1 = L_{j+1}(G)` : ambient `Face n (j+1)`-indexed matrix, supported on
  `Gk × Gk`, equal to `L^up_{j+1}(Gk1) + L^down_{j+1}` on that block.
-/

open Finset Matrix

namespace HodgeMonotonicity

variable {n : ℕ}

/-- `v_σ = ∂ 1_σ`, evaluated at the face `τ`. -/
noncomputable def vVec {j : ℕ} (σ : Face n (j + 1)) (τ : Face n j) : ℝ :=
  bd (Pi.single σ.1 (1 : ℝ) : Ext n) τ.1

lemma vVec_eq {j : ℕ} (σ : Face n (j + 1)) (τ : Face n j) :
    vVec σ τ = ∑ v ∈ τ.1ᶜ, if insert v τ.1 = σ.1 then insertSign v τ.1 else 0 := by
  unfold vVec
  rw [show bd (Pi.single σ.1 (1 : ℝ) : Ext n) τ.1 = _ from rfl]
  unfold bd
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ τ.1)]
  have h1 : ∑ v ∈ Finset.univ.filter (fun v => v ∈ τ.1), contr v (Pi.single σ.1 (1 : ℝ) : Ext n) τ.1
      = 0 := Finset.sum_eq_zero fun v hv => by simp [contr_apply, (Finset.mem_filter.mp hv).2]
  rw [h1, zero_add]
  have : (Finset.univ.filter (fun v => v ∉ τ.1)) = τ.1ᶜ := by ext v; simp
  rw [this]
  refine Finset.sum_congr rfl fun v hv => ?_
  simp [contr_apply, Finset.mem_compl.mp hv, Pi.single_apply, eq_comm]

lemma ext_single_face {j : ℕ} (σ : Face n j) (s : Finset (Fin n)) :
    Chain.ext (Pi.single σ (1 : ℝ) : Chain n j) s = (Pi.single σ.1 (1 : ℝ) : Ext n) s := by
  by_cases h : s.card = j + 1
  · by_cases hs : s = σ.1
    · subst hs; simp [Chain.ext, h]
    · have : (⟨s, h⟩ : Face n j) ≠ σ := fun e => hs (congrArg Subtype.val e)
      simp [Chain.ext, h, Pi.single_apply, this, hs]
  · have : s ≠ σ.1 := fun e => h (by rw [e]; exact σ.2)
    simp [Chain.ext, h, Pi.single_apply, this]

/-- `v_σ = ∂ 1_σ` for the typed boundary `∂ : C_{j+1} → C_j`. -/
theorem vVec_eq_boundary {j : ℕ} (σ : Face n (j + 1)) (τ : Face n j) :
    vVec σ τ = boundary n j (Pi.single σ (1 : ℝ)) τ := by
  unfold boundary vVec
  rw [← bd_ext_eq]
  congr 1
  funext s
  exact (ext_single_face σ s).symm

lemma ip_single (s : Finset (Fin n)) (y : Ext n) : ip (Pi.single s (1 : ℝ) : Ext n) y = y s := by
  unfold ip
  simp [Pi.single_apply]

lemma ip_single' (s : Finset (Fin n)) (y : Ext n) : ip y (Pi.single s (1 : ℝ) : Ext n) = y s := by
  rw [ip_comm, ip_single]

lemma ip_bd_eq (a b : Ext n) : ip (bd a) b = ip a (cobd b) := by
  rw [ip_comm, ← ip_cobd, ip_comm]

/-- Pairing of `v_σ` with a chain is the coboundary. -/
lemma vVec_dot {j : ℕ} (σ : Face n (j + 1)) (x : Chain n j) :
    ∑ τ, vVec σ τ * x τ = coface x σ := by
  have h1 : ∑ τ : Face n j, vVec σ τ * x τ = ip (bd (Pi.single σ.1 (1 : ℝ) : Ext n)) x.ext := by
    unfold ip
    rw [sum_face (j := j) (fun s => bd (Pi.single σ.1 (1 : ℝ) : Ext n) s * x.ext s)
      (fun s hs => by simp [x.hom s hs])]
    exact Finset.sum_congr rfl fun τ _ => by rw [Chain.ext_face]; rfl
  rw [h1, ip_bd_eq, ip_single, cobd_ext_eq_coface]

lemma vVec_eq_cobd {j : ℕ} (τ : Face n (j + 1)) (g : Face n j) :
    vVec τ g = cobd (Pi.single g.1 (1 : ℝ) : Ext n) τ.1 := by
  unfold vVec
  rw [← ip_single g.1 (bd (Pi.single τ.1 (1 : ℝ) : Ext n)), ← ip_cobd, ip_single']

lemma vVec_dot_down {j : ℕ} (g : Face n j) (x : Chain n (j + 1)) :
    ∑ τ, vVec τ g * x τ = bd x.ext g.1 := by
  have h1 : ∑ τ : Face n (j + 1), vVec τ g * x τ
      = ip (cobd (Pi.single g.1 (1 : ℝ) : Ext n)) x.ext := by
    unfold ip
    rw [sum_face (j := j + 1) (fun s => cobd (Pi.single g.1 (1 : ℝ) : Ext n) s * x.ext s)
      (fun s hs => by simp [x.hom s hs])]
    exact Finset.sum_congr rfl fun τ _ => by rw [Chain.ext_face, vVec_eq_cobd]
  rw [h1, ip_cobd, ip_single]

/-- The up-Laplacian `L_j^up(F) = ∑_{σ ∈ F} v_σ v_σᵀ`. -/
noncomputable def upLaplacianMat (n j : ℕ) (F : Finset (Face n (j + 1))) :
    Matrix (Face n j) (Face n j) ℝ :=
  Matrix.of fun τ τ' => ∑ σ ∈ F, vVec σ τ * vVec σ τ'

/-- The down-Laplacian `L_{j+1}^down = ∂_{j+1}ᵀ ∂_{j+1}` on `(j+1)`-chains. -/
noncomputable def downLaplacianMat (n j : ℕ) : Matrix (Face n (j + 1)) (Face n (j + 1)) ℝ :=
  Matrix.of fun τ τ' => ∑ g : Face n j, vVec τ g * vVec τ' g

/-- Generic Gram-type matrices. -/
lemma quad_gram {ι α : Type*} [Fintype α] (I : Finset ι) (f : ι → α → ℝ) (x : α → ℝ) :
    x ⬝ᵥ ((Matrix.of fun a b => ∑ i ∈ I, f i a * f i b) *ᵥ x) = ∑ i ∈ I, (∑ a, f i a * x a) ^ 2 := by
  have h1 : ∀ i, (∑ a, f i a * x a) ^ 2 = ∑ a, ∑ b, x a * (f i a * f i b * x b) := by
    intro i
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [h1]
  have h2 : x ⬝ᵥ ((Matrix.of fun a b => ∑ i ∈ I, f i a * f i b) *ᵥ x)
      = ∑ a, ∑ b, ∑ i ∈ I, x a * (f i a * f i b * x b) := by
    simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [h2]
  calc ∑ a, ∑ b, ∑ i ∈ I, x a * (f i a * f i b * x b)
      = ∑ a, ∑ i ∈ I, ∑ b, x a * (f i a * f i b * x b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i ∈ I, ∑ a, ∑ b, x a * (f i a * f i b * x b) := Finset.sum_comm

lemma gram_isHermitian {ι α : Type*} (I : Finset ι) (f : ι → α → ℝ) :
    (Matrix.of fun a b => ∑ i ∈ I, f i a * f i b).IsHermitian := by
  ext a b
  simp [Matrix.conjTranspose_apply, mul_comm]

lemma gram_posSemidef {ι α : Type*} [Fintype α] (I : Finset ι) (f : ι → α → ℝ) :
    (Matrix.of fun a b => ∑ i ∈ I, f i a * f i b).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gram_isHermitian I f) fun x => ?_
  rw [star_trivial, quad_gram]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

lemma isHermitian_upLaplacianMat (n j : ℕ) (F : Finset (Face n (j + 1))) :
    (upLaplacianMat n j F).IsHermitian :=
  gram_isHermitian F (fun σ τ => vVec σ τ)

lemma posSemidef_upLaplacianMat (n j : ℕ) (F : Finset (Face n (j + 1))) :
    (upLaplacianMat n j F).PosSemidef :=
  gram_posSemidef F (fun σ τ => vVec σ τ)

lemma isHermitian_downLaplacianMat (n j : ℕ) : (downLaplacianMat n j).IsHermitian :=
  gram_isHermitian Finset.univ (fun (g : Face n j) (τ : Face n (j + 1)) => vVec τ g)

lemma posSemidef_downLaplacianMat (n j : ℕ) : (downLaplacianMat n j).PosSemidef :=
  gram_posSemidef Finset.univ (fun (g : Face n j) (τ : Face n (j + 1)) => vVec τ g)

/-- `xᵀ L_j^up(F) x = ∑_σ (v_σᵀ x)²`. -/
theorem upLaplacianMat_quad (n j : ℕ) (F : Finset (Face n (j + 1))) (x : Chain n j) :
    x ⬝ᵥ (upLaplacianMat n j F *ᵥ x) = upQuad n j F x := by
  unfold upLaplacianMat upQuad
  rw [quad_gram F (fun σ τ => vVec σ τ) x]
  exact Finset.sum_congr rfl fun σ _ => by rw [vVec_dot]

/-- `xᵀ L_{j+1}^down x = ‖∂ x‖²`. -/
theorem downLaplacianMat_quad (n j : ℕ) (x : Chain n (j + 1)) :
    x ⬝ᵥ (downLaplacianMat n j *ᵥ x) = ∑ g : Face n j, (bd x.ext g.1) ^ 2 := by
  unfold downLaplacianMat
  rw [quad_gram Finset.univ (fun (g : Face n j) (τ : Face n (j + 1)) => vVec τ g) x]
  exact Finset.sum_congr rfl fun g _ => by rw [vVec_dot_down]

/-- `xᵀ L_{j+1}^down x = downQuad` of `x`. -/
theorem downLaplacianMat_quad' (n j : ℕ) (x : Chain n (j + 1)) :
    x ⬝ᵥ (downLaplacianMat n j *ᵥ x) = downQuad n (j + 1) x := by
  rw [downLaplacianMat_quad, downQuad_eq, nsq_eq]
  exact (sum_face (j := j) (fun s => (bd x.ext s) ^ 2)
    (fun s hs => by simp [(x.hom).bd s hs])).symm

/-! ### Masked (subcomplex) matrices -/

/-- Zero out all entries outside `p × p`. -/
def maskMat {α : Type*} (A : Matrix α α ℝ) (p : α → Prop) [DecidablePred p] : Matrix α α ℝ :=
  Matrix.of fun i j => if p i ∧ p j then A i j else 0

lemma maskMat_quad {α : Type*} [Fintype α] (A : Matrix α α ℝ) (p : α → Prop) [DecidablePred p]
    (x : α → ℝ) : x ⬝ᵥ (maskMat A p *ᵥ x) = maskVec p x ⬝ᵥ (A *ᵥ maskVec p x) := by
  have e1 : ∀ (M : Matrix α α ℝ) (v : α → ℝ),
      v ⬝ᵥ (M *ᵥ v) = ∑ i, v i * ∑ j, M i j * v j := fun M v => rfl
  rw [e1, e1]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p i
  · simp only [maskVec, hi, if_true, maskMat, Matrix.of_apply, true_and]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : p j <;> simp [hj]
  · simp [maskVec, hi, maskMat]

lemma maskMat_isHermitian {α : Type*} {A : Matrix α α ℝ} (hA : A.IsHermitian) (p : α → Prop)
    [DecidablePred p] : (maskMat A p).IsHermitian := by
  ext i j
  have := congrFun (congrFun hA.eq i) j
  simp only [Matrix.conjTranspose_apply, star_trivial, maskMat, Matrix.of_apply] at this ⊢
  by_cases hi : p i <;> by_cases hj : p j <;> simp [hi, hj, this]

lemma maskMat_posSemidef {α : Type*} [Fintype α] {A : Matrix α α ℝ} (hA : A.PosSemidef)
    (p : α → Prop) [DecidablePred p] : (maskMat A p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (maskMat_isHermitian hA.isHermitian p) fun x => ?_
  rw [star_trivial, maskMat_quad]
  simpa using hA.dotProduct_mulVec_nonneg (maskVec p x)

/-- The Hodge Laplacian `L_{m+1}(G) = L^up_{m+1}(G_{m+2}) + L^down_{m+1}` of the two-level family
`(Gk, Gk1)`, as an ambient `Face n (m+1)`-indexed matrix supported on the block `Gk × Gk`. -/
noncomputable def hodgeLaplacianMat (n m : ℕ) (Gk : Finset (Face n (m + 1)))
    (Gk1 : Finset (Face n (m + 1 + 1))) : Matrix (Face n (m + 1)) (Face n (m + 1)) ℝ :=
  maskMat (upLaplacianMat n (m + 1) Gk1 + downLaplacianMat n m) (· ∈ Gk)

/-- The Hodge Laplacian of the subcomplex, indexed by the faces of `Gk` only. -/
noncomputable def hodgeLaplacianSub (n m : ℕ) (Gk : Finset (Face n (m + 1)))
    (Gk1 : Finset (Face n (m + 1 + 1))) : Matrix Gk Gk ℝ :=
  (upLaplacianMat n (m + 1) Gk1 + downLaplacianMat n m).submatrix
    (Subtype.val : Gk → Face n (m + 1)) Subtype.val

lemma isHermitian_hodgeLaplacianMat (n m : ℕ) (Gk : Finset (Face n (m + 1)))
    (Gk1 : Finset (Face n (m + 1 + 1))) : (hodgeLaplacianMat n m Gk Gk1).IsHermitian :=
  maskMat_isHermitian ((isHermitian_upLaplacianMat _ _ _).add (isHermitian_downLaplacianMat _ _)) _

lemma posSemidef_hodgeLaplacianMat (n m : ℕ) (Gk : Finset (Face n (m + 1)))
    (Gk1 : Finset (Face n (m + 1 + 1))) : (hodgeLaplacianMat n m Gk Gk1).PosSemidef :=
  maskMat_posSemidef ((posSemidef_upLaplacianMat _ _ _).add (posSemidef_downLaplacianMat _ _)) _

lemma posSemidef_hodgeLaplacianSub (n m : ℕ) (Gk : Finset (Face n (m + 1)))
    (Gk1 : Finset (Face n (m + 1 + 1))) : (hodgeLaplacianSub n m Gk Gk1).PosSemidef :=
  ((posSemidef_upLaplacianMat _ _ _).add (posSemidef_downLaplacianMat _ _)).submatrix _

lemma isHermitian_hodgeLaplacianSub (n m : ℕ) (Gk : Finset (Face n (m + 1)))
    (Gk1 : Finset (Face n (m + 1 + 1))) : (hodgeLaplacianSub n m Gk Gk1).IsHermitian :=
  (posSemidef_hodgeLaplacianSub n m Gk Gk1).isHermitian

/-- Quadratic form of the Hodge Laplacian. -/
theorem hodgeLaplacianMat_quad (n m : ℕ) (Gk : Finset (Face n (m + 1)))
    (Gk1 : Finset (Face n (m + 1 + 1))) (x : Chain n (m + 1)) :
    x ⬝ᵥ (hodgeLaplacianMat n m Gk Gk1 *ᵥ x)
      = upQuad n (m + 1) Gk1 (maskVec (· ∈ Gk) x) + downQuad n (m + 1) (maskVec (· ∈ Gk) x) := by
  unfold hodgeLaplacianMat
  rw [maskMat_quad, Matrix.add_mulVec, dotProduct_add, upLaplacianMat_quad,
    downLaplacianMat_quad']

lemma dotProduct_self_eq_normSq {j : ℕ} (x : Chain n j) : x ⬝ᵥ x = normSq x := by
  unfold dotProduct normSq; exact Finset.sum_congr rfl fun s _ => (sq _).symm

end HodgeMonotonicity
