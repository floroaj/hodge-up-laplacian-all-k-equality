import HodgeAllK.Classification

open Finset Matrix SimpleGraph HodgeMonotonicity
namespace HodgeAllK

theorem complete_value (n j : ℕ) (hn : j+2 ≤ n) : lambdaUp (⊤ : SimpleGraph (Fin n)) j = n := by
  let G : SimpleGraph (Fin n) := ⊤
  let W := (univ : Finset (Fin n))
  have hsize : W.card = n := by simp [W]
  have hall := clique_parts (s := W) (G := G) (fun _ _ _ _ h => h)
  rw [hsize] at hall
  have hpart : Parts G W (j+2) := (parts_iff (by omega)).mpr (hn.trans ((parts_iff (by omega)).mp hall))
  have lower := join_bound (j+1) W hpart
  rw [hsize, topOn_univ] at lower
  exact le_antisymm (lambda_le_card G j) lower

/-- Boundary of the oriented top simplex, with inherited vertex order. -/
noncomputable def fullBoundary (k : ℕ) : Chain (k+2) k :=
  vVec (⟨univ, by simp⟩ : Face (k+2) (k+1))

def firstFacet (k : ℕ) : Face (k+2) k := ⟨univ.erase 0, by simp⟩

theorem fullBoundary_first (k : ℕ) : fullBoundary k (firstFacet k) = 1 := by
  rw [fullBoundary, vVec_eq]
  change (∑ v ∈ ((univ : Finset (Fin (k+2))).erase 0)ᶜ,
    if insert v (univ.erase 0) = univ then insertSign v (univ.erase 0) else 0) = 1
  have hcomp : ((univ : Finset (Fin (k+2))).erase 0)ᶜ = {0} := by ext; simp
  rw [hcomp, sum_singleton, insert_erase (mem_univ _), ite_eq_left rfl]
  simp [insertSign]

theorem fullBoundary_eigen (k : ℕ) :
    Eigen (⊤ : SimpleGraph (Fin (k+2))) k ((k+2 : ℕ) : ℝ) (fullBoundary k) := by
  let x := fullBoundary k
  let f : Ext (k+2) := Pi.single univ 1
  have hf : Hom (k+1+1) f := by
    intro s hs
    have hn : s ≠ univ := fun he => hs (by simp [he])
    simp [f, hn]
  have hraw : x.ext = bd f := Chain.ext_eq_of_hom hf.bd
  have hz : bd x.ext = 0 := by rw [hraw, bd_bd]
  have pr : project (Clique (⊤ : SimpleGraph (Fin (k+2)))) (cobd x.ext) = cobd x.ext := by
    funext s
    exact ite_eq_left (fun _ _ _ _ h => h)
  funext τ
  change (lap _ k *ᵥ x) τ = (k+2 : ℕ) * x τ
  rw [← Chain.ext_face (lap _ k *ᵥ x) τ, ext_lap, pr]
  have h := hodge_op x.ext τ.val
  rw [hz, show cobd (0 : Ext (k+2)) τ.val = 0 by simp [cobd_eq_sum], add_zero, Chain.ext_face] at h
  exact h

/-- Each instance contains numerical predecessor and current values, an explicit
oriented nonzero witness and face, and applications of both classification theorems. -/
def SimplexConclusion (k : ℕ) : Prop :=
    let G : SimpleGraph (Fin (k+2)) := ⊤
    let x := fullBoundary k
    let τ := firstFacet k
    lambdaUp G (k-1) = (k+2 : ℕ) ∧ lambdaUp G k = (k+2 : ℕ) ∧ x τ = 1 ∧
    Eigen G k (lambdaUp G (k-1)) x ∧
    (∃ U : Finset (Fin (k+2)), (U.card : ℝ) = lambdaUp G (k-1) ∧ IsKJoin G k U) ∧
    ((U_set G τ).card : ℝ) = lambdaUp G (k-1) ∧ IsKJoin G k (U_set G τ)

theorem simplex_instance (k : ℕ) (hk : 1 ≤ k) : SimplexConclusion k := by
  unfold SimplexConclusion
  dsimp only
  have hp := complete_value (k+2) (k-1) (by omega)
  have hc := complete_value (k+2) k le_rfl
  have hpos : 0 < lambdaUp (⊤ : SimpleGraph (Fin (k+2))) (k-1) := hp ▸ Nat.cast_pos.mpr (by omega)
  have heq := hc.trans hp.symm
  have heav : Eigen (⊤ : SimpleGraph (Fin (k+2))) k (lambdaUp ⊤ (k-1)) (fullBoundary k) :=
    hp ▸ fullBoundary_eigen k
  have ht : fullBoundary k (firstFacet k) ≠ 0 := (fullBoundary_first k).trans_ne one_ne_zero
  exact ⟨hp,hc,fullBoundary_first k,heav,(main_theorem hk hpos).mp heq,
    support_form hk heq hpos (fun h => ht (congrFun h _)) heav ht⟩

theorem triangle_k1 : SimplexConclusion 1 := simplex_instance 1 (by decide)
theorem tetrahedron_k2 : SimplexConclusion 2 := simplex_instance 2 (by decide)

end HodgeAllK
