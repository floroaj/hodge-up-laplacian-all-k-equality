import HodgeMonotonicity.Eigenvalues

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# Problem 5.5 (Lu–Shi–Stanić–Wang–Wang): the Helmholtzian of a graph

For a finite simple graph `G` on `Fin n` with clique complex (edges = `graphEdges G`,
triangles = `cliqueTriangles G`), `λ_max(L_1(G)) = λ_max(L_0(G))` where `L_0 = G.lapMatrix ℝ`.
-/

open Finset Matrix SimpleGraph

namespace HodgeMonotonicity

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The `j`-faces of the clique complex of `G`. -/
def cliqueFaces (j : ℕ) : Finset (Face n j) :=
  Finset.univ.filter fun s => ∀ a ∈ s.1, ∀ b ∈ s.1, a ≠ b → G.Adj a b

/-- The edges of `G` as `1`-faces. -/
def graphEdges : Finset (Face n 1) := cliqueFaces G 1

/-- The triangles (`3`-cliques) of `G` as `2`-faces. -/
def cliqueTriangles : Finset (Face n 2) := cliqueFaces G 2

lemma mem_cliqueFaces {j : ℕ} (s : Face n j) :
    s ∈ cliqueFaces G j ↔ ∀ a ∈ s.1, ∀ b ∈ s.1, a ≠ b → G.Adj a b := by
  simp [cliqueFaces]

/-- `(graphEdges G, cliqueTriangles G)` is a downward-closed two-level family. -/
lemma downClosed_cliqueFaces (j : ℕ) :
    DownClosed (cliqueFaces G j) (cliqueFaces G (j + 1)) := by
  intro σ hσ τ hτ
  rw [mem_cliqueFaces] at hσ ⊢
  intro a ha b hb hab
  exact hσ a (hτ ha) b (hτ hb) hab

lemma downClosed_graph : DownClosed (graphEdges G) (cliqueTriangles G) :=
  downClosed_cliqueFaces G 1

/-- The vertex `{v}` as a `0`-face. -/
def vertexFace (v : Fin n) : Face n 0 := ⟨{v}, by simp⟩

lemma vertexFace_bijective : Function.Bijective (vertexFace (n := n)) := by
  constructor
  · intro a b h
    have := congrArg Subtype.val h
    simpa [vertexFace] using this
  · rintro ⟨s, hs⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by simpa using hs)
    exact ⟨a, rfl⟩

/-- Vertex restriction of a `0`-chain. -/
def vertexVec (x : Chain n 0) : Fin n → ℝ := fun v => x (vertexFace v)

lemma pair_inj {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (h : ({a, b} : Finset (Fin n)) = {c, d}) : a = c ∧ b = d := by
  have h1 : a ∈ ({c, d} : Finset (Fin n)) := h ▸ (by simp)
  have h2 : b ∈ ({c, d} : Finset (Fin n)) := h ▸ (by simp)
  have h3 : c ∈ ({a, b} : Finset (Fin n)) := h.symm ▸ (by simp)
  have h4 : d ∈ ({a, b} : Finset (Fin n)) := h.symm ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
  simp only [Fin.ext_iff, Fin.lt_def] at h1 h2 h3 h4 hab hcd ⊢
  omega

/-- The set of ordered pairs `i < j` joined by an edge. -/
def edgePairs : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2

lemma edges_image_val :
    (graphEdges G).image (Subtype.val : Face n 1 → Finset (Fin n))
      = (edgePairs G).image (fun p => ({p.1, p.2} : Finset (Fin n))) := by
  ext s
  simp only [Finset.mem_image, graphEdges, mem_cliqueFaces, Finset.mem_filter, Finset.mem_univ,
    true_and, edgePairs, Prod.exists]
  constructor
  · rintro ⟨⟨t, ht⟩, hcl, rfl⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (by simpa using ht)
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, ⟨h, hcl a (by simp) b (by simp) hab⟩, rfl⟩
    · exact ⟨b, a, ⟨h, hcl b (by simp) a (by simp) hab.symm⟩, Finset.pair_comm _ _⟩
  · rintro ⟨a, b, ⟨hlt, hadj⟩, rfl⟩
    refine ⟨⟨{a, b}, by simp [Finset.card_pair (ne_of_lt hlt)]⟩, ?_, rfl⟩
    intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl huv

lemma cobd_pair (x : Chain n 0) {a b : Fin n} (hab : a < b) :
    cobd x.ext ({a, b} : Finset (Fin n)) = vertexVec x b - vertexVec x a := by
  have hne : a ≠ b := ne_of_lt hab
  have e : cobd x.ext ({a, b} : Finset (Fin n)) = ∑ w ∈ ({a, b} : Finset (Fin n)),
      insertSign w (({a, b} : Finset (Fin n)).erase w) * x.ext (({a, b} : Finset (Fin n)).erase w) := by
    unfold cobd
    simp only [wedge_apply]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e, Finset.sum_pair hne]
  have h1 : ({a, b} : Finset (Fin n)).erase a = {b} := by
    rw [Finset.erase_insert (by simpa using hne)]
  have h2 : ({a, b} : Finset (Fin n)).erase b = {a} := by
    rw [Finset.erase_insert_of_ne hne, Finset.erase_singleton]
    simp
  have s1 : insertSign a ({b} : Finset (Fin n)) = 1 := by
    simp [insertSign, Finset.filter_singleton, not_lt.mpr hab.le]
  have s2 : insertSign b ({a} : Finset (Fin n)) = -1 := by
    simp [insertSign, Finset.filter_singleton, hab]
  have x1 : x.ext {b} = vertexVec x b := by simp [Chain.ext, vertexVec, vertexFace]
  have x2 : x.ext {a} = vertexVec x a := by simp [Chain.ext, vertexVec, vertexFace]
  rw [h1, h2, s1, s2, x1, x2]; ring

/-- Graph Laplacian quadratic form via the edge pairs. -/
lemma lap_quad_eq_pairs (y : Fin n → ℝ) :
    y ⬝ᵥ ((G.lapMatrix ℝ) *ᵥ y) = ∑ p ∈ edgePairs G, (y p.2 - y p.1) ^ 2 := by
  have h := G.lapMatrix_toLinearMap₂' ℝ y
  rw [Matrix.toLinearMap₂'_apply'] at h
  rw [h]
  set F : Fin n × Fin n → ℝ := fun p => (y p.1 - y p.2) ^ 2 with hF
  have hsum : ∑ i, ∑ j, (if G.Adj i j then (y i - y j) ^ 2 else 0)
      = ∑ p : Fin n × Fin n, if G.Adj p.1 p.2 then F p else 0 := by
    exact (Fintype.sum_prod_type' (fun i j => if G.Adj i j then (y i - y j) ^ 2 else 0)).symm
  rw [hsum]
  have hsplit : ∀ p : Fin n × Fin n, (if G.Adj p.1 p.2 then F p else 0)
      = (if p.1 < p.2 ∧ G.Adj p.1 p.2 then F p else 0)
        + (if p.2 < p.1 ∧ G.Adj p.1 p.2 then F p else 0) := by
    intro p
    by_cases hA : G.Adj p.1 p.2
    · have hne : p.1 ≠ p.2 := G.ne_of_adj hA
      rcases lt_or_gt_of_ne hne with h | h
      · simp [hA, h, not_lt.mpr h.le]
      · simp [hA, h, not_lt.mpr h.le]
    · simp [hA]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hswap : ∑ p : Fin n × Fin n, (if p.2 < p.1 ∧ G.Adj p.1 p.2 then F p else 0)
      = ∑ p : Fin n × Fin n, (if p.1 < p.2 ∧ G.Adj p.1 p.2 then F p else 0) := by
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hF]
    by_cases hA : G.Adj p.2 p.1
    · simp [hA, G.adj_comm p.1 p.2, sq]; split <;> ring
    · simp [hA, G.adj_comm p.1 p.2]
  rw [hswap]
  have hP : ∑ p : Fin n × Fin n, (if p.1 < p.2 ∧ G.Adj p.1 p.2 then F p else 0)
      = ∑ p ∈ edgePairs G, (y p.2 - y p.1) ^ 2 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hF]; ring
  rw [hP]; ring

lemma upQuad_graphEdges (x : Chain n 0) :
    upQuad n 0 (graphEdges G) x
      = vertexVec x ⬝ᵥ ((G.lapMatrix ℝ) *ᵥ vertexVec x) := by
  rw [lap_quad_eq_pairs, upQuad_eq_image, edges_image_val,
    Finset.sum_image]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have := (Finset.mem_filter.mp hp).2.1
    rw [cobd_pair x this]
  · intro p hp q hq h
    have hp' := (Finset.mem_filter.mp hp).2.1
    have hq' := (Finset.mem_filter.mp hq).2.1
    have := pair_inj hp' hq' h
    exact Prod.ext this.1 this.2

/-- `upQuad` of the graph edges is the Laplacian quadratic form (`toLinearMap₂'` form). -/
theorem upQuad_graphEdges_eq_lapMatrix (x : Chain n 0) :
    upQuad n 0 (graphEdges G) x
      = Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) (vertexVec x) (vertexVec x) := by
  rw [upQuad_graphEdges, Matrix.toLinearMap₂'_apply']

/-- `L_0^up(E)` on `Face n 0` and the graph Laplacian have the same `maxEig`. -/
theorem maxEig_upLaplacianMat_graph_eq :
    maxEig (isHermitian_upLaplacianMat n 0 (graphEdges G))
      = maxEig (G.isHermitian_lapMatrix ℝ) := by
  let e : Fin n ≃ Face n 0 := Equiv.ofBijective vertexFace vertexFace_bijective
  refine maxEig_eq_of_rayleigh (posSemidef_upLaplacianMat n 0 _) _
    (G.posSemidef_lapMatrix ℝ) _ fun μ hμ => ?_
  have hdot : ∀ x : Face n 0 → ℝ, vertexVec x ⬝ᵥ vertexVec x = x ⬝ᵥ x := by
    intro x
    unfold dotProduct vertexVec
    exact Equiv.sum_comp e (fun f => x f * x f)
  constructor
  · intro h y
    set x : Face n 0 → ℝ := fun f => y (e.symm f) with hx
    have hv : vertexVec x = y := by
      funext v; simp only [vertexVec, hx]
      have : vertexFace v = e v := rfl
      rw [this, Equiv.symm_apply_apply]
    have := h x
    rw [upLaplacianMat_quad, upQuad_graphEdges, hv, ← hdot x, hv] at this
    exact this
  · intro h x
    have := h (vertexVec x)
    rw [upLaplacianMat_quad, upQuad_graphEdges, ← hdot x]
    exact this

/-- The Helmholtzian `L_1(G) = ∂_2 ∂_2ᵀ + ∂_1ᵀ ∂_1` of the clique complex, as an ambient
`Face n 1`-indexed matrix supported on the edges. -/
noncomputable def helmholtzianMat : Matrix (Face n 1) (Face n 1) ℝ :=
  hodgeLaplacianMat n 0 (graphEdges G) (cliqueTriangles G)

/-- The Helmholtzian indexed by the edges of `G` only. -/
noncomputable def helmholtzianSub : Matrix (graphEdges G) (graphEdges G) ℝ :=
  hodgeLaplacianSub n 0 (graphEdges G) (cliqueTriangles G)

lemma isHermitian_helmholtzianMat : (helmholtzianMat G).IsHermitian :=
  isHermitian_hodgeLaplacianMat n 0 _ _

lemma isHermitian_helmholtzianSub : (helmholtzianSub G).IsHermitian :=
  isHermitian_hodgeLaplacianSub n 0 _ _

/-- **Problem 5.5 (Lu–Shi–Stanić–Wang–Wang), ambient form:**
`λ_max(L_1(G)) = λ_max(L_0(G))`. -/
theorem maxEig_helmholtzianMat_eq_lap :
    maxEig (isHermitian_helmholtzianMat G) = maxEig (G.isHermitian_lapMatrix ℝ) := by
  rw [← maxEig_upLaplacianMat_graph_eq G]
  exact maxEig_hodgeLaplacianMat_eq n 0 (graphEdges G) (cliqueTriangles G) (downClosed_graph G)

/-- **Problem 5.5, edge-indexed (subcomplex) form.** -/
theorem maxEig_helmholtzianSub_eq_lap :
    maxEig (isHermitian_helmholtzianSub G) = maxEig (G.isHermitian_lapMatrix ℝ) := by
  rw [← maxEig_upLaplacianMat_graph_eq G]
  exact maxEig_hodgeLaplacianSub_eq n 0 (graphEdges G) (cliqueTriangles G) (downClosed_graph G)

/-- Polarisation: symmetric matrices with equal quadratic forms are equal. -/
lemma matrix_eq_of_quad_eq {α : Type*} [Fintype α] [DecidableEq α] (M N : Matrix α α ℝ)
    (hM : M.IsSymm) (hN : N.IsSymm)
    (h : ∀ x : α → ℝ, x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (N *ᵥ x)) : M = N := by
  have hD : (M - N).IsSymm := hM.sub hN
  have hq : ∀ x : α → ℝ, x ⬝ᵥ ((M - N) *ᵥ x) = 0 := fun x => by
    rw [Matrix.sub_mulVec, dotProduct_sub, h x, sub_self]
  have hentry : ∀ a b, (Pi.single a (1 : ℝ) : α → ℝ) ⬝ᵥ ((M - N) *ᵥ (Pi.single b (1 : ℝ) : α → ℝ))
      = (M - N) a b := by
    intro a b
    simp [Matrix.mulVec_single_one, dotProduct_single]
  ext i j
  have h1 := hq (Pi.single i 1 + Pi.single j 1)
  have h2 := hq (Pi.single i 1)
  have h3 := hq (Pi.single j 1)
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct] at h1
  rw [hentry, hentry, hentry, hentry] at h1
  rw [hentry] at h2 h3
  have hs : (M - N) j i = (M - N) i j := by
    have := congrFun (congrFun hD.eq i) j
    simpa [Matrix.transpose_apply] using this
  have : (M - N) i j = 0 := by linarith
  have := sub_eq_zero.mp (by simpa using this)
  exact this

lemma vertexVec_comp_symm (e : Fin n ≃ Face n 0) (he : ∀ v, e v = vertexFace v)
    (y : Fin n → ℝ) : vertexVec (fun f => y (e.symm f)) = y := by
  funext v
  simp only [vertexVec]
  rw [← he v, Equiv.symm_apply_apply]

/-- **Matrix-level identification at `k = 0`:** the up-Laplacian of the edges, read on the vertex
faces `{v}`, is exactly the graph Laplacian `D - A`. -/
theorem upLaplacianMat_graphEdges_eq_lapMatrix :
    (upLaplacianMat n 0 (graphEdges G)).submatrix vertexFace vertexFace = G.lapMatrix ℝ := by
  let e : Fin n ≃ Face n 0 := Equiv.ofBijective vertexFace vertexFace_bijective
  have he : ∀ v, e v = vertexFace v := fun v => rfl
  have hsub : (upLaplacianMat n 0 (graphEdges G)).submatrix vertexFace vertexFace
      = (upLaplacianMat n 0 (graphEdges G)).submatrix e e := rfl
  rw [hsub]
  apply matrix_eq_of_quad_eq
  · have := (isHermitian_upLaplacianMat n 0 (graphEdges G)).submatrix e
    unfold Matrix.IsSymm
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using this.eq
  · exact G.isSymm_lapMatrix ℝ
  · intro y
    set X : Face n 0 → ℝ := fun f => y (e.symm f) with hX
    have h1 : y ⬝ᵥ ((upLaplacianMat n 0 (graphEdges G)).submatrix e e *ᵥ y)
        = X ⬝ᵥ (upLaplacianMat n 0 (graphEdges G) *ᵥ X) := by
      have e1 : ∀ {γ : Type _} [Fintype γ] (M : Matrix γ γ ℝ) (v : γ → ℝ),
          v ⬝ᵥ (M *ᵥ v) = ∑ i, v i * ∑ j, M i j * v j := fun M v => rfl
      rw [e1, e1]
      rw [← Equiv.sum_comp e (fun a => X a * ∑ b, upLaplacianMat n 0 (graphEdges G) a b * X b)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hXi : X (e i) = y i := by simp [hX]
      rw [hXi]
      congr 1
      rw [← Equiv.sum_comp e (fun b => upLaplacianMat n 0 (graphEdges G) (e i) b * X b)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hXj : X (e j) = y j := by simp [hX]
      rw [hXj]; rfl
    rw [h1, upLaplacianMat_quad, upQuad_graphEdges, vertexVec_comp_symm e he y]

end HodgeMonotonicity
