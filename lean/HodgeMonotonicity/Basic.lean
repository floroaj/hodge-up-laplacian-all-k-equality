import HodgeMonotonicity.Exterior

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# Simplicial faces, chains, boundary, and the Laplacian matrices

* `Face n j`  : `j`-faces of the full simplex on `Fin n` (subsets with `j + 1` vertices).
* `Chain n j` : real `j`-chains `Face n j → ℝ`.
* `boundary n j : Chain n (j+1) → Chain n j` is the boundary `∂_{j+1}` (index shifted so that no
  subtraction is needed); `boundary0 : Chain n 0 → ℝ` is the augmented boundary `∂_0 = 1ᵀ`.
* `upQuad n j F x = ∑_{σ ∈ F} (v_σᵀ x)²`, `v_σ = ∂ 1_σ`, for `F ⊆ Face n (j+1)`.
* `downQuad n j z = ‖∂_j z‖²` (augmented for `j = 0`).
-/

open Finset

namespace HodgeMonotonicity

variable {n : ℕ}

/-- `j`-faces of the full simplex on `Fin n`: subsets with `j + 1` elements. -/
abbrev Face (n j : ℕ) : Type := { s : Finset (Fin n) // s.card = j + 1 }

/-- Real `j`-chains. -/
abbrev Chain (n j : ℕ) : Type := Face n j → ℝ

namespace Chain

/-- Extension by zero of a chain to all subsets. -/
def ext {j : ℕ} (z : Chain n j) : Ext n :=
  fun s => if h : s.card = j + 1 then z ⟨s, h⟩ else 0

lemma ext_face {j : ℕ} (z : Chain n j) (s : Face n j) : z.ext s.1 = z s := by
  simp [ext, s.2]

lemma hom {j : ℕ} (z : Chain n j) : Hom (j + 1) z.ext := by
  intro s hs; simp [ext, hs]

lemma ext_eq_of_hom {j : ℕ} {y : Ext n} (hy : Hom (j + 1) y) :
    Chain.ext (fun s : Face n j => y s.1) = y := by
  funext s
  by_cases h : s.card = j + 1
  · simp [ext, h]
  · simp [ext, h, hy s h]

end Chain

/-- Sum over `Face n j` of a function of the underlying set. -/
lemma sum_face {j : ℕ} (g : Finset (Fin n) → ℝ) (hg : ∀ s, s.card ≠ j + 1 → g s = 0) :
    ∑ s, g s = ∑ s : Face n j, g s.1 := by
  have h1 : ∑ s, g s = ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter
      (fun s => s.card = j + 1), g s := by
    symm
    apply Finset.sum_filter_of_ne
    intro x _ hx
    by_contra h
    exact hx (hg x h)
  rw [h1]
  exact Finset.sum_subtype _ (fun x => by simp) _

/-- Zero out coordinates outside `p`. -/
def maskVec {α : Type*} (p : α → Prop) [DecidablePred p] (x : α → ℝ) : α → ℝ :=
  fun i => if p i then x i else 0

/-- Squared norm of a chain. -/
def normSq {j : ℕ} (z : Chain n j) : ℝ := ∑ s, z s ^ 2

/-- Inner product of chains. -/
def chainInner {j : ℕ} (y z : Chain n j) : ℝ := ∑ s, y s * z s

lemma normSq_eq_nsq {j : ℕ} (z : Chain n j) : normSq z = nsq z.ext := by
  rw [nsq_eq, sum_face (j := j) (fun s => z.ext s ^ 2)
    (fun s hs => by simp [z.hom s hs])]
  exact Finset.sum_congr rfl fun s _ => by rw [Chain.ext_face]

lemma chainInner_eq_ip {j : ℕ} (y z : Chain n j) : chainInner y z = ip y.ext z.ext := by
  unfold ip
  rw [sum_face (j := j) (fun s => y.ext s * z.ext s) (fun s hs => by simp [y.hom s hs])]
  exact Finset.sum_congr rfl fun s _ => by rw [Chain.ext_face, Chain.ext_face]

lemma normSq_nonneg {j : ℕ} (z : Chain n j) : 0 ≤ normSq z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ### Boundary and coboundary -/

/-- The boundary `∂_{j+1} : C_{j+1} → C_j`,
`(∂ z)_g = ∑_{v ∉ g} ε(v, g) z_{g ∪ {v}}`. -/
def boundary (n j : ℕ) (z : Chain n (j + 1)) : Chain n j :=
  fun g => ∑ v ∈ g.1ᶜ, insertSign v g.1 * z.ext (insert v g.1)

/-- The augmented boundary `∂_0 = 1ᵀ : C_0 → ℝ`. -/
def boundary0 (z : Chain n 0) : ℝ := ∑ v : Fin n, z.ext {v}

/-- `v_σᵀ x = ∑_{w ∈ σ} ε(w, σ \ w) x_{σ \ w}`: the coboundary of `x` at `σ`. -/
def coface {j : ℕ} (x : Chain n j) (σ : Face n (j + 1)) : ℝ :=
  ∑ w ∈ σ.1, insertSign w (σ.1.erase w) * x.ext (σ.1.erase w)

/-- The quadratic form `x ↦ ∑_{σ ∈ F} (v_σᵀ x)²` of the up-Laplacian `L_j^up(F)`. -/
def upQuad (n j : ℕ) (F : Finset (Face n (j + 1))) (x : Chain n j) : ℝ :=
  ∑ σ ∈ F, coface x σ ^ 2

/-- All `(j+1)`-faces. -/
def fullFaces (n j : ℕ) : Finset (Face n (j + 1)) := Finset.univ

/-- The quadratic form `z ↦ ‖∂_j z‖²` (augmented for `j = 0`) of the down-Laplacian. -/
def downQuad (n j : ℕ) (z : Chain n j) : ℝ :=
  ∑ g ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
    (∑ v ∈ gᶜ, insertSign v g * z.ext (insert v g)) ^ 2

lemma cobd_ext_eq_coface {j : ℕ} (x : Chain n j) (σ : Face n (j + 1)) :
    cobd x.ext σ.1 = coface x σ := by
  unfold coface
  show ∑ w, wedge w x.ext σ.1 = _
  simp only [wedge_apply]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma bd_ext_eq {j : ℕ} (z : Chain n j) (g : Finset (Fin n)) :
    bd z.ext g = ∑ v ∈ gᶜ, insertSign v g * z.ext (insert v g) := by
  unfold bd
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ g)]
  have h1 : ∑ v ∈ Finset.univ.filter (fun v => v ∈ g), contr v z.ext g = 0 :=
    Finset.sum_eq_zero fun v hv => by simp [contr_apply, (Finset.mem_filter.mp hv).2]
  rw [h1, zero_add]
  have : (Finset.univ.filter (fun v => v ∉ g)) = gᶜ := by ext v; simp
  rw [this]
  exact Finset.sum_congr rfl fun v hv => by simp [contr_apply, Finset.mem_compl.mp hv]

lemma upQuad_eq {j : ℕ} (F : Finset (Face n (j + 1))) (x : Chain n j) :
    upQuad n j F x = ∑ σ ∈ F, (cobd x.ext σ.1) ^ 2 := by
  unfold upQuad
  exact Finset.sum_congr rfl fun σ _ => by rw [cobd_ext_eq_coface]

lemma downQuad_eq {j : ℕ} (z : Chain n j) : downQuad n j z = nsq (bd z.ext) := by
  rw [nsq_eq]
  have hh : Hom j (bd z.ext) := (z.hom).bd
  have := (Finset.sum_subset (Finset.subset_univ (Finset.powersetCard j (Finset.univ : Finset (Fin n))))
    (f := fun s => (bd z.ext s) ^ 2) (fun s _ hs => by
      have : s.card ≠ j := fun h => hs (by simp [h])
      simp [hh s this]))
  rw [← this]
  exact Finset.sum_congr rfl fun g _ => by rw [bd_ext_eq]

lemma cobd_eq_sum (x : Ext n) (s : Finset (Fin n)) :
    cobd x s = ∑ w ∈ s, insertSign w (s.erase w) * x (s.erase w) := by
  unfold cobd
  simp only [wedge_apply]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- `downQuad` for `j + 1` is `‖∂ z‖²` for the genuine boundary `∂ : C_{j+1} → C_j`. -/
lemma downQuad_succ {j : ℕ} (z : Chain n (j + 1)) : downQuad n (j + 1) z = normSq (boundary n j z) := by
  rw [downQuad_eq, nsq_eq]
  have hh : Hom (j + 1) (bd z.ext) := (z.hom).bd
  rw [sum_face (j := j) (fun s => (bd z.ext s) ^ 2) (fun s hs => by simp [hh s hs])]
  unfold normSq boundary
  exact Finset.sum_congr rfl fun g _ => by rw [bd_ext_eq]

/-- `downQuad` for `j = 0` is `(∂_0 z)²` for the augmented boundary `∂_0 = 1ᵀ`. -/
lemma downQuad_zero (z : Chain n 0) : downQuad n 0 z = boundary0 z ^ 2 := by
  unfold downQuad boundary0
  rw [Finset.powersetCard_zero, Finset.sum_singleton]
  congr 1
  rw [Finset.compl_empty]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [insertSign]

end HodgeMonotonicity
