import HodgeMonotonicity.EqualityTools

/-! Ambient chain spaces and the equality case of the surplus identity. -/

open Finset Matrix HodgeMonotonicity

namespace HodgeAllK

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

noncomputable def lambdaUp (j : ℕ) : ℝ :=
  maxEig (isHermitian_upLaplacianMat n j (cliqueFaces G (j + 1)))

noncomputable abbrev lap (j : ℕ) := upLaplacianMat n j (cliqueFaces G (j + 1))

def misses (s : Finset (Fin n)) (u : Fin n) := s.filter (fun v => ¬ G.Adj u v)

def visible (s : Finset (Fin n)) := univ.filter fun u => u ∈ s ∨ (misses G s u).card ≤ 1

def U_set {k : ℕ} (τ : Face n k) := visible G τ.val

def IsKJoin (k : ℕ) (U : Finset (Fin n)) : Prop := by
  classical
  exact k + 2 ≤ Fintype.card (G.induce (U : Set (Fin n)))ᶜ.ConnectedComponent

theorem isKJoin_iff {k : ℕ} {U : Finset (Fin n)} :
    IsKJoin G k U ↔ k + 2 ≤ Nat.card (G.induce (U : Set (Fin n)))ᶜ.ConnectedComponent := by
  classical
  rw [IsKJoin, Nat.card_eq_fintype_card]

def Eigen (k : ℕ) (m : ℝ) (x : Chain n k) : Prop := lap G k *ᵥ x = m • x

theorem lambda_zero : lambdaUp G 0 = maxEig (G.isHermitian_lapMatrix ℝ) :=
  maxEig_upLaplacianMat_graph_eq G

theorem lambda_nonneg (j : ℕ) : 0 ≤ lambdaUp G j := maxEig_nonneg (posSemidef_upLaplacianMat ..) _

theorem lambda_step (j : ℕ) : lambdaUp G (j+1) ≤ lambdaUp G j :=
  maxEig_upLaplacianMat_le n j _ _ (downClosed_cliqueFaces G (j+1))

theorem lambda_le_card (j : ℕ) : lambdaUp G j ≤ n := by
  induction j with
  | zero => simpa [lambda_zero] using maxEig_lap_le_card G
  | succ j ih => exact (lambda_step G j).trans ih

theorem eigen_exists {j : ℕ} (hp : 0 < lambdaUp G j) :
    ∃ x : Chain n j, x ≠ 0 ∧ Eigen G j (lambdaUp G j) x := by
  classical
  by_cases h : Nonempty (Face n j)
  · have := h
    exact exists_mulVec_eq_maxEig _
  · exact False.elim ((ne_of_gt hp) (maxEig_of_isEmpty _ h))

theorem rayleigh_le {j : ℕ} (x : Chain n j) :
    upQuad n j (cliqueFaces G (j+1)) x ≤ lambdaUp G j * normSq x := by
  simpa only [lambdaUp, upLaplacianMat_quad, dotProduct_self_eq_normSq] using
    quad_le_of_maxEig_le (isHermitian_upLaplacianMat n j (cliqueFaces G (j+1))) le_rfl x

theorem eigen_quad {j : ℕ} {m : ℝ} {x : Chain n j} (he : Eigen G j m x) :
    upQuad n j (cliqueFaces G (j+1)) x = m * normSq x := by
  rw [← upLaplacianMat_quad, he, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_normSq]

theorem eigen_of_quad {j : ℕ} {m : ℝ} {x : Chain n j} (hb : lambdaUp G j ≤ m)
    (hq : upQuad n j (cliqueFaces G (j+1)) x = m * normSq x) : Eigen G j m x := by
  apply mulVec_eq_of_quad_eq (isHermitian_upLaplacianMat ..) (quad_le_of_maxEig_le _ hb)
  rwa [upLaplacianMat_quad, dotProduct_self_eq_normSq]

theorem eigen_support {j : ℕ} {m : ℝ} {x : Chain n j} (hm : m ≠ 0) (he : Eigen G j m x)
    (f : Face n j) (hf : f ∉ cliqueFaces G j) : x f = 0 := by
  have h := congrFun he f
  have hz : (lap G j *ᵥ x) f = 0 := by
    unfold Matrix.mulVec dotProduct lap
    apply Finset.sum_eq_zero
    intro i _
    exact mul_eq_zero_of_left (upLaplacianMat_eq_zero_off (downClosed_cliqueFaces G j) f i (fun h => hf h.1)) _
  change (lap G j *ᵥ x) f = m * x f at h
  exact (mul_eq_zero.mp (h.symm.trans hz)).resolve_left hm

theorem ambient_block (j : ℕ) :
    maxEig (posSemidef_upLaplacianSub n j (cliqueFaces G j) (cliqueFaces G (j+1))).isHermitian
      = lambdaUp G j := maxEig_subcomplex_upLaplacian_eq n j _ _ (downClosed_cliqueFaces G j)

theorem contraction_slack {j : ℕ} (x : Chain n (j+1)) (w : Fin n) :
    contrSlack ((cliqueFaces G (j+1)).image Subtype.val) (lambdaUp G j) (contr w x.ext) =
      lambdaUp G j * normSq (contraction w x) - upQuad n j (cliqueFaces G (j+1)) (contraction w x) := by
  rw [← contraction_ext]
  set y := contraction w x
  unfold contrSlack
  have h := sum_split ((cliqueFaces G (j+1)).image Subtype.val) (fun s => (cobd y.ext s)^2)
  rw [← nsq_eq, ← upQuad_eq_image] at h
  rw [normSq_eq_nsq]
  linarith [nsq_cobd_add_nsq_bd y.ext]

/-- F2 on the full simplex. The index of the witness is written as a successor so
that the contracted chain and the predecessor operator have definitionally matching types. -/
theorem witness_characterization {j : ℕ} {x : Chain n (j+1)} (hp : 0 < lambdaUp G j)
    (he : Eigen G (j+1) (lambdaUp G j) x) :
    (∀ f, f ∉ cliqueFaces G (j+1) → x f = 0) ∧ downQuad n (j+1) x = 0 ∧
    (∀ σ : Face n (j+1+1), σ ∉ cliqueFaces G (j+1+1) →
      omegaN ((cliqueFaces G (j+1)).image Subtype.val) σ.1 ≤ j+1 → coface x σ = 0) ∧
    ∀ w, Eigen G j (lambdaUp G j) (contraction w x) := by
  let F := cliqueFaces G (j+1)
  let T := cliqueFaces G (j+1+1)
  let μ := lambdaUp G j
  have hS := eigen_support G hp.ne' he
  have hm : maskVec (· ∈ F) x = x := by
    funext f
    by_cases hf : f ∈ F
    · simp [maskVec, hf]
    · simp [maskVec, hf, hS f hf]
  let A := sigmaSurplus (j+1) (F.image Subtype.val) (T.image Subtype.val) x.ext
  let B := fun w => contrSlack (F.image Subtype.val) μ (contr w x.ext)
  have ha (s) : 0 ≤ A s :=
    sigmaSurplus_nonneg _ _ (downClosed_raw (downClosed_cliqueFaces G (j+1))) _ x.hom s
  have hb (w) : 0 ≤ B w := by
    change 0 ≤ contrSlack _ _ _
    rw [contraction_slack]
    exact sub_nonneg.mpr (rayleigh_le G _)
  have hd : 0 ≤ downQuad n (j+1) x := by rw [downQuad_eq]; exact nsq_nonneg _
  have hs := surplus_identity n j F T μ x
  change _ = downQuad n (j+1) (maskVec (· ∈ F) x) + ∑ s, A s + ∑ w, B w at hs
  rw [hm] at hs
  have split : upQuad n (j+1) (fullFaces n (j+1)) x =
      upQuad n (j+1) T x + upQuad n (j+1) Tᶜ x := (sum_add_sum_compl ..).symm
  have H := hodge_identity n (j+1) x
  rw [split, show upQuad n (j+1) T x = μ * normSq x from eigen_quad G he] at H
  have hz : downQuad n (j+1) x + ∑ s, A s + ∑ w, B w = 0 := by rw [← hs]; nlinarith [H]
  have hA := sum_nonneg (s := univ) fun s _ => ha s
  have hB := sum_nonneg (s := univ) fun w _ => hb w
  have ha0 := (sum_eq_zero_iff_of_nonneg (s := univ) fun s _ => ha s).mp (by linarith : ∑ s, A s = 0)
  have hb0 := (sum_eq_zero_iff_of_nonneg (s := univ) fun w _ => hb w).mp (by linarith : ∑ w, B w = 0)
  refine ⟨hS, by linarith, ?_, ?_⟩
  · intro σ hσ hω
    have h := ha0 σ.1 (mem_univ _)
    have hT : σ.1 ∉ T.image Subtype.val := fun hs => hσ ((mem_image_val_iff T σ).mp hs)
    have ho : (omegaN (F.image Subtype.val) σ.1 : ℝ) ≤ (j : ℝ)+1 := by exact_mod_cast hω
    simp only [A, sigmaSurplus, wt, ite_eq_right hT, one_mul, Nat.cast_add, Nat.cast_one,
      cobd_ext_eq_coface] at h
    by_contra hn
    have hpos := sq_pos_of_ne_zero hn
    nlinarith [mul_nonneg (sub_nonneg.mpr ho) hpos.le,
      sq_nonneg (cobd (restr (F.image Subtype.val) x.ext) σ.1)]
  · intro w
    apply eigen_of_quad G le_rfl
    have h := hb0 w (mem_univ _)
    change contrSlack _ _ _ = 0 at h
    rw [contraction_slack] at h
    linarith

end HodgeAllK
