import HodgeMonotonicity.Helmholtzian

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Toolkit for the `k = 1` equality analysis

* Generic Laplacian quadratic forms `lapQ K h = ∑_{i,j} [i ∼ j] (h_i - h_j)²` on any finite vertex
  type, the complement identity `L(K) + L(Kᶜ) = N·I - J`, the bound `λ_max(L(K)) ≤ N`, and the
  splitting of `lapQ` along a vertex set (induced subgraphs).
* Rayleigh lemmas: attained `maxEig`, Rayleigh maximisers are eigenvectors.
* The dictionary between `1`-chains and antisymmetric matrices: `edgeMat x w u = (h^w)_u`
  (the signed contraction), `matChain`, row sums `↔ ∂`, the circulation formula for cofaces of
  `3`-sets and `omegaN` on `3`-sets.
-/

open Finset Matrix SimpleGraph

namespace HodgeMonotonicity

/-! ### Generic Laplacian quadratic forms -/

section Lap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Twice the Laplacian quadratic form: `∑_{i,j} [i ∼ j] (h_i - h_j)²`. -/
def lapQ (K : SimpleGraph V) [DecidableRel K.Adj] (h : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if K.Adj i j then (h i - h j) ^ 2 else 0

variable (K : SimpleGraph V) [DecidableRel K.Adj]

lemma lapQ_eq (h : V → ℝ) : lapQ K h = 2 * (h ⬝ᵥ (K.lapMatrix ℝ *ᵥ h)) := by
  have := K.lapMatrix_toLinearMap₂' ℝ h
  rw [Matrix.toLinearMap₂'_apply'] at this
  rw [this, lapQ]; ring

lemma lapQ_nonneg (h : V → ℝ) : 0 ≤ lapQ K h :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity

lemma dot_self_eq (h : V → ℝ) : h ⬝ᵥ h = ∑ i, h i ^ 2 := by
  unfold dotProduct; exact Finset.sum_congr rfl fun i _ => (sq _).symm

lemma dot_self_nonneg (h : V → ℝ) : 0 ≤ h ⬝ᵥ h := by
  rw [dot_self_eq]; positivity

lemma dot_self_pos {h : V → ℝ} (hh : h ≠ 0) : 0 < h ⬝ᵥ h := by
  rcases (dot_self_nonneg h).lt_or_eq with h1 | h1
  · exact h1
  · exact absurd (dotProduct_self_eq_zero.mp h1.symm) hh

lemma sum_sum_sq_sub (h : V → ℝ) :
    ∑ i, ∑ j, (h i - h j) ^ 2
      = 2 * (Fintype.card V : ℝ) * ∑ i, h i ^ 2 - 2 * (∑ i, h i) ^ 2 := by
  have e : ∀ i, ∑ j, (h i - h j) ^ 2
      = (Fintype.card V : ℝ) * h i ^ 2 + ∑ j, h j ^ 2 - 2 * h i * ∑ j, h j := by
    intro i
    have : ∀ j, (h i - h j) ^ 2 = h i ^ 2 + h j ^ 2 - 2 * h i * h j := fun j => by ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Finset.mul_sum]
  simp_rw [e]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- `lapQ K + lapQ Kᶜ` is the complete-graph form. -/
lemma lapQ_add_compl (h : V → ℝ) : lapQ K h + lapQ Kᶜ h = ∑ i, ∑ j, (h i - h j) ^ 2 := by
  unfold lapQ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hK : K.Adj i j
    · simp [hK, compl_adj]
    · simp [hK, compl_adj, hij]

lemma lap_quad_le_card (x : V → ℝ) :
    x ⬝ᵥ (K.lapMatrix ℝ *ᵥ x) ≤ (Fintype.card V : ℝ) * (x ⬝ᵥ x) := by
  have h1 := lapQ_add_compl K x
  have h2 := lapQ_nonneg Kᶜ x
  rw [sum_sum_sq_sub, lapQ_eq] at h1
  rw [dot_self_eq]
  nlinarith [sq_nonneg (∑ i, x i)]

/-- `λ_max(L(K)) ≤ |V|`. -/
lemma maxEig_lap_le_card : maxEig (K.isHermitian_lapMatrix ℝ) ≤ Fintype.card V :=
  (maxEig_le_iff (K.posSemidef_lapMatrix ℝ) _ _).mpr ⟨by positivity, lap_quad_le_card K⟩

lemma maxEig_lap_nonneg : 0 ≤ maxEig (K.isHermitian_lapMatrix ℝ) :=
  maxEig_nonneg (K.posSemidef_lapMatrix ℝ) _

lemma lap_rayleigh (x : V → ℝ) :
    x ⬝ᵥ (K.lapMatrix ℝ *ᵥ x) ≤ maxEig (K.isHermitian_lapMatrix ℝ) * (x ⬝ᵥ x) :=
  quad_le_of_maxEig_le _ le_rfl x

/-- The all-ones matrix. -/
def onesMat : Matrix V V ℝ := Matrix.of fun _ _ => 1

lemma onesMat_mulVec (h : V → ℝ) : onesMat *ᵥ h = fun _ => ∑ i, h i := by
  funext a; simp [onesMat, mulVec, dotProduct]

/-- `L(K) + L(Kᶜ) = |V| I - J`. -/
lemma lap_add_lap_compl :
    K.lapMatrix ℝ + Kᶜ.lapMatrix ℝ = (Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - onesMat := by
  apply matrix_eq_of_quad_eq
  · exact (K.isSymm_lapMatrix ℝ).add (Kᶜ.isSymm_lapMatrix ℝ)
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
    congr 1
  · intro x
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, onesMat_mulVec]
    have h1 := lapQ_add_compl K x
    rw [sum_sum_sq_sub, lapQ_eq, lapQ_eq] at h1
    have h2 : x ⬝ᵥ (fun _ => ∑ i, x i) = (∑ i, x i) ^ 2 := by
      simp [dotProduct, ← Finset.sum_mul, sq]
    rw [h2, smul_eq_mul, dot_self_eq]
    linarith

/-- Eigenvectors of `L(K)` orthogonal to `𝟙` are eigenvectors of `L(Kᶜ)`. -/
lemma lap_compl_mulVec_of_eig {h : V → ℝ} {μ : ℝ} (he : K.lapMatrix ℝ *ᵥ h = μ • h)
    (hs : ∑ i, h i = 0) : Kᶜ.lapMatrix ℝ *ᵥ h = ((Fintype.card V : ℝ) - μ) • h := by
  have e := congrArg (fun M => M *ᵥ h) (lap_add_lap_compl K)
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    onesMat_mulVec, hs, he] at e
  funext a
  have := congrFun e a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  linarith

/-- Sums over a set-coerced subtype. -/
lemma sum_set_subtype (s : Set V) [DecidablePred (· ∈ s)] [Fintype s] (f : V → ℝ) :
    ∑ i : s, f i = ∑ i, if i ∈ s then f i else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

/-- The induced-subgraph form, read on the ambient vertex set. -/
lemma lapQ_induce (s : Set V) [DecidablePred (· ∈ s)] [Fintype s] (h : V → ℝ) :
    lapQ (K.induce s) (fun i : s => h i)
      = ∑ i, ∑ j, if i ∈ s ∧ j ∈ s ∧ K.Adj i j then (h i - h j) ^ 2 else 0 := by
  unfold lapQ
  have e1 : ∀ i : s, ∑ j : s, (if (K.induce s).Adj i j then (h i - h j) ^ 2 else 0)
      = ∑ j, if j ∈ s ∧ K.Adj i j then (h i - h j) ^ 2 else 0 := by
    intro i
    have : ∀ j : s, (if (K.induce s).Adj i j then (h i - h j) ^ 2 else 0)
        = (fun j : V => if K.Adj i j then (h i - h j) ^ 2 else 0) j := fun j => by
      simp [SimpleGraph.comap_adj]
    rw [Finset.sum_congr rfl (fun j _ => this j),
      sum_set_subtype s (fun j : V => if K.Adj i j then (h i - h j) ^ 2 else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ s <;> by_cases ha : K.Adj i j <;> simp [hj, ha]
  rw [Finset.sum_congr rfl (fun i _ => e1 i),
    sum_set_subtype s (fun i => ∑ j, if j ∈ s ∧ K.Adj i j then (h i - h j) ^ 2 else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [hi]
  · simp [hi]

/-- Splitting `lapQ` of a vector supported on `s`. -/
lemma lapQ_split (s : Set V) [DecidablePred (· ∈ s)] (h : V → ℝ) (hh : ∀ i, i ∉ s → h i = 0) :
    lapQ K h = ∑ i, ∑ j, (if i ∈ s ∧ j ∈ s ∧ K.Adj i j then (h i - h j) ^ 2 else 0)
      + 2 * ∑ i, ∑ j, if i ∈ s ∧ j ∉ s ∧ K.Adj i j then h i ^ 2 else 0 := by
  unfold lapQ
  have term : ∀ i j, (if K.Adj i j then (h i - h j) ^ 2 else 0)
      = (if i ∈ s ∧ j ∈ s ∧ K.Adj i j then (h i - h j) ^ 2 else 0)
        + (if i ∈ s ∧ j ∉ s ∧ K.Adj i j then h i ^ 2 else 0)
        + (if j ∈ s ∧ i ∉ s ∧ K.Adj j i then h j ^ 2 else 0) := by
    intro i j
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> by_cases ha : K.Adj i j <;>
      simp [hi, hj, ha, K.adj_comm j i, hh i, hh j]
  simp_rw [term]
  simp only [Finset.sum_add_distrib]
  have hswap : ∑ i, ∑ j, (if j ∈ s ∧ i ∉ s ∧ K.Adj j i then h j ^ 2 else 0)
      = ∑ i, ∑ j, (if i ∈ s ∧ j ∉ s ∧ K.Adj i j then h i ^ 2 else 0) := Finset.sum_comm
  rw [hswap]; ring

/-- Extension by zero from a set-coerced subtype. -/
noncomputable def extSet (s : Set V) [DecidablePred (· ∈ s)] (y : s → ℝ) : V → ℝ :=
  fun i => if hi : i ∈ s then y ⟨i, hi⟩ else 0

lemma extSet_restrict (s : Set V) [DecidablePred (· ∈ s)] (y : s → ℝ) :
    (fun i : s => extSet s y i) = y := by
  funext i; simp [extSet, i.2]

lemma extSet_zero (s : Set V) [DecidablePred (· ∈ s)] (y : s → ℝ) (i : V) (hi : i ∉ s) :
    extSet s y i = 0 := by simp [extSet, hi]

lemma dot_restrict (s : Set V) [DecidablePred (· ∈ s)] [Fintype s] (h : V → ℝ)
    (hh : ∀ i, i ∉ s → h i = 0) :
    (fun i : s => h i) ⬝ᵥ (fun i : s => h i) = h ⬝ᵥ h := by
  rw [dot_self_eq, dot_self_eq, sum_set_subtype s (fun i => h i ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [hi]
  · simp [hi, hh i hi]

/-- **Induced subgraphs have smaller `λ_max`.** -/
lemma maxEig_induce_le (s : Set V) [DecidablePred (· ∈ s)] [Fintype s] :
    maxEig ((K.induce s).isHermitian_lapMatrix ℝ) ≤ maxEig (K.isHermitian_lapMatrix ℝ) := by
  rw [maxEig_le_iff ((K.induce s).posSemidef_lapMatrix ℝ) _]
  refine ⟨maxEig_lap_nonneg K, fun y => ?_⟩
  set h := extSet s y
  have hh : ∀ i, i ∉ s → h i = 0 := extSet_zero s y
  have hy : (fun i : s => h i) = y := extSet_restrict s y
  have e1 := lapQ_induce K s h
  have e2 := lapQ_split K s h hh
  rw [hy] at e1
  have hB : 0 ≤ ∑ i, ∑ j, (if i ∈ s ∧ j ∉ s ∧ K.Adj i j then h i ^ 2 else 0) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  have h3 := lap_rayleigh K h
  have h4 := dot_restrict s h hh
  rw [hy] at h4
  rw [lapQ_eq] at e1 e2
  rw [h4]
  nlinarith

end Lap

/-! ### Rayleigh lemmas -/

section Ray

variable {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℝ}

lemma le_maxEig_of_quad (hA : A.IsHermitian) {μ : ℝ} {x : α → ℝ} (hx : x ≠ 0)
    (h : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) : μ ≤ maxEig hA := by
  by_contra hlt
  push Not at hlt
  have hpos := dot_self_pos hx
  have := quad_le_of_maxEig_le hA le_rfl x
  nlinarith

/-- A Rayleigh maximiser is an eigenvector. -/
lemma mulVec_eq_of_quad_eq (hA : A.IsHermitian) {μ : ℝ}
    (hle : ∀ y : α → ℝ, y ⬝ᵥ (A *ᵥ y) ≤ μ * (y ⬝ᵥ y)) {x : α → ℝ}
    (hx : x ⬝ᵥ (A *ᵥ x) = μ * (x ⬝ᵥ x)) : A *ᵥ x = μ • x := by
  set B : Matrix α α ℝ := μ • (1 : Matrix α α ℝ) - A with hBdef
  have hB : B.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hBdef, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hA.eq, star_trivial]
  have hBq : ∀ y : α → ℝ, y ⬝ᵥ (B *ᵥ y) = μ * (y ⬝ᵥ y) - y ⬝ᵥ (A *ᵥ y) := by
    intro y
    rw [hBdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  have hP : B.PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hB fun y => by
      rw [star_trivial, hBq]; linarith [hle y]
  have h0 : star x ⬝ᵥ (B *ᵥ x) = 0 := by rw [star_trivial, hBq, hx]; ring
  have h1 := hP.dotProduct_mulVec_zero_iff.mp h0
  rw [hBdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
  exact h1.symm

lemma exists_mulVec_eq_maxEig [Nonempty α] (hA : A.IsHermitian) :
    ∃ v : α → ℝ, v ≠ 0 ∧ A *ᵥ v = maxEig hA • v := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ‹Nonempty α›) hA.eigenvalues
  refine ⟨(hA.eigenvectorBasis i).ofLp, ?_, ?_⟩
  · intro h0
    have := eigenvector_dot hA i
    rw [h0] at this; simp at this
  · have hm : maxEig hA = hA.eigenvalues i := by
      unfold maxEig; rw [dif_pos ‹Nonempty α›]; exact hi
    rw [hm]; exact hA.mulVec_eigenvectorBasis i

lemma maxEig_of_isEmpty (hA : A.IsHermitian) (h : ¬ Nonempty α) : maxEig hA = 0 := by
  unfold maxEig; rw [dif_neg h]

end Ray

/-! ### `1`-chains as antisymmetric matrices -/

section Dict

variable {n : ℕ}

/-- The matrix `X_{wu} = (h^w)_u` of a `1`-chain (signed contraction at the apex `w`). -/
def edgeMat (x : Chain n 1) (w u : Fin n) : ℝ := contraction w x (vertexFace u)

lemma edgeMat_eq (x : Chain n 1) (w u : Fin n) :
    edgeMat x w u = if w = u then 0 else insertSign w {u} * x.ext {w, u} := by
  simp [edgeMat, contraction, vertexFace]

lemma insertSign_single_of_lt {u w : Fin n} (h : w < u) : insertSign w ({u} : Finset (Fin n)) = 1 := by
  simp [insertSign, Finset.filter_singleton, not_lt.mpr h.le]

lemma insertSign_single_of_gt {u w : Fin n} (h : u < w) :
    insertSign w ({u} : Finset (Fin n)) = -1 := by
  simp [insertSign, Finset.filter_singleton, h]

lemma edgeMat_self (x : Chain n 1) (u : Fin n) : edgeMat x u u = 0 := by
  simp [edgeMat_eq]

lemma edgeMat_of_lt (x : Chain n 1) {a b : Fin n} (h : a < b) : edgeMat x a b = x.ext {a, b} := by
  rw [edgeMat_eq, if_neg (ne_of_lt h), insertSign_single_of_lt h, one_mul]

lemma edgeMat_of_gt (x : Chain n 1) {a b : Fin n} (h : b < a) :
    edgeMat x a b = - x.ext {b, a} := by
  rw [edgeMat_eq, if_neg (ne_of_gt h), insertSign_single_of_gt h, Finset.pair_comm]; ring

lemma edgeMat_antisymm (x : Chain n 1) (u v : Fin n) : edgeMat x u v = - edgeMat x v u := by
  rcases lt_trichotomy u v with h | rfl | h
  · rw [edgeMat_of_lt x h, edgeMat_of_gt x h]; ring
  · rw [edgeMat_self]; ring
  · rw [edgeMat_of_gt x h, edgeMat_of_lt x h]

lemma ext_add {j : ℕ} (x y : Chain n j) (s : Finset (Fin n)) :
    (x + y).ext s = x.ext s + y.ext s := by
  unfold Chain.ext; split_ifs <;> simp

lemma ext_smul {j : ℕ} (c : ℝ) (x : Chain n j) (s : Finset (Fin n)) :
    (c • x).ext s = c * x.ext s := by
  unfold Chain.ext; split_ifs <;> simp

lemma edgeMat_add (x y : Chain n 1) : edgeMat (x + y) = edgeMat x + edgeMat y := by
  funext w u; simp only [edgeMat_eq, ext_add, Pi.add_apply]; split_ifs <;> ring

lemma edgeMat_smul (c : ℝ) (x : Chain n 1) : edgeMat (c • x) = c • edgeMat x := by
  funext w u; simp only [edgeMat_eq, ext_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

lemma face1_eq (f : Face n 1) : ∃ a b : Fin n, a < b ∧ f.1 = {a, b} := by
  obtain ⟨a, b, hab, hf⟩ := Finset.card_eq_two.mp (by simpa using f.2)
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, hf⟩
  · exact ⟨b, a, h, by rw [hf, Finset.pair_comm]⟩

lemma chain_eq_edgeMat (x : Chain n 1) (f : Face n 1) {a b : Fin n} (hab : a < b)
    (hf : f.1 = {a, b}) : x f = edgeMat x a b := by
  rw [edgeMat_of_lt x hab, ← hf, Chain.ext_face]

lemma chain_eq_of_edgeMat {x y : Chain n 1} (h : edgeMat x = edgeMat y) : x = y := by
  funext f
  obtain ⟨a, b, hab, hf⟩ := face1_eq f
  rw [chain_eq_edgeMat x f hab hf, chain_eq_edgeMat y f hab hf, h]

/-- From an (antisymmetric) matrix back to a `1`-chain. -/
def matChain (M : Fin n → Fin n → ℝ) : Chain n 1 :=
  fun f => ∑ a ∈ f.1, ∑ b ∈ f.1, (if a < b then (1 : ℝ) else 0) * M a b

lemma matChain_pair (M : Fin n → Fin n → ℝ) (f : Face n 1) {a b : Fin n} (hab : a < b)
    (hf : f.1 = {a, b}) : matChain M f = M a b := by
  unfold matChain
  rw [hf, Finset.sum_pair (ne_of_lt hab), Finset.sum_pair (ne_of_lt hab),
    Finset.sum_pair (ne_of_lt hab)]
  simp [hab, not_lt.mpr hab.le]

lemma matChain_ext_pair (M : Fin n → Fin n → ℝ) {a b : Fin n} (hab : a < b) :
    (matChain M).ext {a, b} = M a b := by
  have hc : ({a, b} : Finset (Fin n)).card = 1 + 1 := by
    rw [Finset.card_pair (ne_of_lt hab)]
  have := Chain.ext_face (matChain M) ⟨{a, b}, hc⟩
  rw [this]
  exact matChain_pair M _ hab rfl

lemma edgeMat_matChain (M : Fin n → Fin n → ℝ) (hM : ∀ u v, M u v = - M v u) :
    edgeMat (matChain M) = M := by
  funext a b
  rcases lt_trichotomy a b with h | rfl | h
  · rw [edgeMat_of_lt _ h, matChain_ext_pair M h]
  · rw [edgeMat_self]; have := hM a a; linarith
  · rw [edgeMat_of_gt _ h, matChain_ext_pair M h, hM a b]

lemma matChain_edgeMat (x : Chain n 1) : matChain (edgeMat x) = x := by
  funext f
  obtain ⟨a, b, hab, hf⟩ := face1_eq f
  rw [matChain_pair _ f hab hf, chain_eq_edgeMat x f hab hf]

lemma matChain_add (M N : Fin n → Fin n → ℝ) : matChain (M + N) = matChain M + matChain N := by
  funext f
  simp only [matChain, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma matChain_smul (c : ℝ) (M : Fin n → Fin n → ℝ) : matChain (c • M) = c • matChain M := by
  funext f
  simp only [matChain, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma edgeMat_eq_zero_iff (x : Chain n 1) : edgeMat x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : edgeMat (0 : Chain n 1) = 0 := by
      have := edgeMat_smul 0 (0 : Chain n 1); simpa using this
    exact chain_eq_of_edgeMat (h.trans h0.symm)
  · intro h; subst h
    have := edgeMat_smul 0 (0 : Chain n 1); simpa using this

/-- The rows of `edgeMat` are the vertex vectors of the contractions. -/
lemma edgeMat_row (x : Chain n 1) (w : Fin n) :
    (fun u => edgeMat x w u) = vertexVec (contraction w x) := rfl

/-- Column sums are the boundary. -/
lemma bd_ext_single (x : Chain n 1) (w : Fin n) :
    bd x.ext {w} = ∑ u, edgeMat x u w := rfl

lemma rowsum_eq_neg_bd (x : Chain n 1) (w : Fin n) :
    ∑ u, edgeMat x w u = - bd x.ext {w} := by
  rw [bd_ext_single, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun u _ => edgeMat_antisymm x w u

lemma downQuad_one_eq_zero_iff (x : Chain n 1) :
    downQuad n 1 x = 0 ↔ ∀ w, ∑ u, edgeMat x w u = 0 := by
  rw [downQuad_eq, nsq_eq_zero_iff]
  constructor
  · intro h w; rw [rowsum_eq_neg_bd, h]; simp
  · intro h
    funext s
    by_cases hs : s.card = 1
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hs
      have := h w
      rw [rowsum_eq_neg_bd] at this
      simp only [Pi.zero_apply]; linarith
    · exact (x.hom.bd) s hs

lemma normSq_chain0 (y : Chain n 0) : normSq y = vertexVec y ⬝ᵥ vertexVec y := by
  let e : Fin n ≃ Face n 0 := Equiv.ofBijective vertexFace vertexFace_bijective
  unfold normSq dotProduct vertexVec
  rw [← Equiv.sum_comp e (fun f => y f ^ 2)]
  exact Finset.sum_congr rfl fun v _ => by rw [sq]; rfl

/-- **Circulation formula.**  For `a < b` and `c ∉ {a, b}`:
`ε(c, {a,b}) (δx)_{{a,b,c}} = X_{ab} + X_{bc} + X_{ca}`. -/
lemma sign_cobd_eq_circ (x : Chain n 1) {a b c : Fin n} (hab : a < b) (hca : c ≠ a)
    (hcb : c ≠ b) :
    insertSign c {a, b} * cobd x.ext (insert c {a, b})
      = edgeMat x a b + edgeMat x b c + edgeMat x c a := by
  have hc : c ∉ ({a, b} : Finset (Fin n)) := by simp [hca, hcb]
  have h := contr_cobd c x.ext {a, b}
  rw [contr_apply, if_neg hc, ← contraction_ext, cobd_pair (contraction c x) hab] at h
  rw [h, ← edgeMat_of_lt x hab]
  have e1 : vertexVec (contraction c x) b = edgeMat x c b := rfl
  have e2 : vertexVec (contraction c x) a = edgeMat x c a := rfl
  rw [e1, e2, edgeMat_antisymm x c b]; ring

lemma cobd_sq_eq_circ_sq (x : Chain n 1) {a b c : Fin n} (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) :
    (cobd x.ext (insert c {a, b})) ^ 2 = (edgeMat x a b + edgeMat x b c + edgeMat x c a) ^ 2 := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [← sign_cobd_eq_circ x h hca hcb, mul_pow, insertSign_sq, one_mul]
  · have h2 := sign_cobd_eq_circ x h hcb hca
    rw [Finset.pair_comm a b]
    calc (cobd x.ext (insert c {b, a})) ^ 2
        = (insertSign c {b, a} * cobd x.ext (insert c {b, a})) ^ 2 := by
          rw [mul_pow, insertSign_sq, one_mul]
      _ = (edgeMat x b a + edgeMat x a c + edgeMat x c b) ^ 2 := by rw [h2]
      _ = _ := by
          rw [edgeMat_antisymm x b a, edgeMat_antisymm x a c, edgeMat_antisymm x c b]; ring

lemma card_three_eq (σ : Finset (Fin n)) (h : σ.card = 3) :
    ∃ a b c : Fin n, a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ σ = insert c {a, b} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h
  exact ⟨y, z, x, hyz, hxy, hxz, rfl⟩

/-- `omegaN` on a `3`-set is a sum of three indicators. -/
lemma omegaN_three (S : Finset (Finset (Fin n))) {a b c : Fin n} (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) :
    (omegaN S (insert c {a, b}) : ℝ)
      = (if ({a, b} : Finset (Fin n)) ∈ S then 0 else 1)
        + (if ({c, b} : Finset (Fin n)) ∈ S then 0 else 1)
        + (if ({c, a} : Finset (Fin n)) ∈ S then 0 else 1) := by
  unfold omegaN
  rw [Finset.natCast_card_filter]
  have hc : c ∉ ({a, b} : Finset (Fin n)) := by simp [hca, hcb]
  have ha : a ∉ ({b} : Finset (Fin n)) := by simp [hab]
  rw [Finset.sum_insert hc, Finset.sum_insert ha, Finset.sum_singleton]
  have e1 : (insert c ({a, b} : Finset (Fin n))).erase c = {a, b} := Finset.erase_insert hc
  have e2 : (insert c ({a, b} : Finset (Fin n))).erase a = {c, b} := by
    rw [Finset.erase_insert_of_ne hca, Finset.erase_insert ha]
  have e3 : (insert c ({a, b} : Finset (Fin n))).erase b = {c, a} := by
    rw [Finset.erase_insert_of_ne hcb, Finset.erase_insert_of_ne hab, Finset.erase_singleton]
    rfl
  rw [e1, e2, e3]
  simp only [ite_not]
  ring

end Dict

end HodgeMonotonicity
