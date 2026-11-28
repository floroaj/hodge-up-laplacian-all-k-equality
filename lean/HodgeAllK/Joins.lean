import HodgeAllK.Necessity
import HodgeAllK.Induced

open Finset Matrix SimpleGraph HodgeMonotonicity
namespace HodgeAllK

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- A partition into r nonempty parts with all cross-part edges present. -/
def Parts (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (r : ℕ) : Prop :=
  ∃ c : Fin n → ℕ, U.image c = range r ∧
    ∀ u ∈ U, ∀ v ∈ U, c u ≠ c v → G.Adj u v

omit [DecidableRel G.Adj] in
theorem parts_iff {U : Finset (Fin n)} {r : ℕ} (hr : 0 < r) : Parts G U r ↔
    r ≤ Nat.card (G.induce (U : Set (Fin n)))ᶜ.ConnectedComponent := by
  classical
  let K := (G.induce (U : Set (Fin n)))ᶜ
  have mk_surj : Function.Surjective K.connectedComponentMk := Quot.mk_surjective
  constructor
  · rintro ⟨c, hcov, hc⟩
    have h (i : Fin r) : ∃ u : U, c u.val = i.val := by
      have hi : i.val ∈ U.image c := hcov ▸ mem_range.mpr i.isLt
      obtain ⟨v, hv, hvi⟩ := mem_image.mp hi
      exact ⟨⟨v,hv⟩, hvi⟩
    choose a ha using h
    have hinj : Function.Injective (fun i => K.connectedComponentMk (a i)) := by
      intro i j hij
      apply Fin.ext
      rw [← ha i, ← ha j]
      apply const_on_component (K := K) (fun v : U => c v.val) _ hij
      intro u v huv
      by_contra hne
      exact huv.2 (hc _ u.property _ v.property hne)
    simpa using Nat.card_le_card_of_injective _ hinj
  · intro h
    have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
    obtain ⟨e : Fin r ↪ K.ConnectedComponent⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := K.ConnectedComponent)
      (by simpa [Nat.card_eq_fintype_card, K] using h)
    let c := fun u : Fin n => if hu : u ∈ U then (Function.invFun e (K.connectedComponentMk ⟨u,hu⟩)).val else 0
    have hc (u : U) : c u.val = (Function.invFun e (K.connectedComponentMk u)).val := dite_eq_left u.property
    refine ⟨c, ?_, ?_⟩
    · ext i
      constructor
      · rintro hi
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
        rw [hc ⟨v,hv⟩]
        exact mem_range.mpr (Fin.isLt _)
      · intro hi
        let j : Fin r := ⟨i, mem_range.mp hi⟩
        obtain ⟨v, hv⟩ := mk_surj (e j)
        exact mem_image.mpr ⟨v.val, v.property, by rw [hc v, hv, Function.leftInverse_invFun e.injective]⟩
    · intro a ha b hb hne
      by_contra hn
      let u : U := ⟨a,ha⟩
      let v : U := ⟨b,hb⟩
      have huv : K.Adj u v := ⟨fun he => hne (congrArg (fun p : U => c p.val) he), hn⟩
      exact hne ((hc u).trans ((congrArg (fun t => (Function.invFun e t).val)
        (ConnectedComponent.sound huv.reachable)).trans (hc v).symm))

omit [DecidableRel G.Adj] in
theorem add_part {I B : Finset (Fin n)} {r : ℕ} (hi : I.Nonempty) (hd : Disjoint I B)
    (hc : ∀ u ∈ I, ∀ v ∈ B, G.Adj u v) (hb : Parts G B r) : Parts G (I ∪ B) (r+1) := by
  obtain ⟨c, hcov, hcross⟩ := hb
  let t := fun i => if i ∈ I then r else c i
  have hb' {v} (hv : v ∈ B) : v ∉ I := fun hi => disjoint_left.mp hd hi hv
  have ht {v} (hv : v ∈ B) : t v = c v := ite_eq_right (hb' hv)
  refine ⟨t, ?_, ?_⟩
  · ext i
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      rcases mem_union.mp hv with hv | hv
      · simp [t, hv]
      · have hcr : c v ∈ range r := hcov ▸ mem_image_of_mem c hv
        rw [ht hv]
        exact mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hcr))
    · intro h
      by_cases hir : i = r
      · obtain ⟨u,hu⟩ := hi
        exact mem_image.mpr ⟨u, mem_union_left _ hu, by simp [t, hu, hir]⟩
      · have hil : i < r := by have := mem_range.mp h; omega
        obtain ⟨v,hv,hvi⟩ := mem_image.mp (show i ∈ B.image c from hcov ▸ mem_range.mpr hil)
        exact mem_image.mpr ⟨v,mem_union_right _ hv,(ht hv).trans hvi⟩
  · intro u hu v hv huv
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
    · exact (huv (by simp [t, hu, hv])).elim
    · exact hc _ hu _ hv
    · exact (hc _ hv _ hu).symm
    · exact hcross _ hu _ hv (by simpa only [ht hu, ht hv] using huv)

theorem join_bound (d : ℕ) (U : Finset (Fin n)) (h : Parts G U (d+1)) :
    (U.card : ℝ) ≤ topOn G U d := by
  induction d generalizing U with
  | zero => exact le_rfl
  | succ d ih =>
    classical
    obtain ⟨c,hcov,hcross⟩ := h
    let I := U.filter (fun u => c u = d+1)
    let B := U.filter (fun u => c u < d+1)
    have hI : I.Nonempty := by
      obtain ⟨u,hu,heu⟩ := mem_image.mp (show d+1 ∈ U.image c from hcov ▸ mem_range.mpr (Nat.lt_succ_self _))
      exact ⟨u,mem_filter.mpr ⟨hu,heu⟩⟩
    have hB : Parts G B (d+1) := by
      refine ⟨c, ?_, fun _ ha _ hb => hcross _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1⟩
      ext i
      constructor
      · intro h
        obtain ⟨u,hu,rfl⟩ := mem_image.mp h
        exact mem_range.mpr (mem_filter.mp hu).2
      · intro hi
        have hbig : i ∈ U.image c := hcov ▸ mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi))
        obtain ⟨u,hu,hui⟩ := mem_image.mp hbig
        exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,hui ▸ mem_range.mp hi⟩,hui⟩
    have dis : Disjoint I B := disjoint_left.mpr fun u hu hb => by
      have := (mem_filter.mp hu).2
      have := (mem_filter.mp hb).2
      omega
    have union : I ∪ B = U := by
      ext u
      constructor
      · intro hu
        exact (mem_union.mp hu).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
      · intro hu
        have hlt := mem_range.mp (hcov ▸ mem_image_of_mem c hu)
        by_cases heq : c u = d+1
        · exact mem_union_left _ (mem_filter.mpr ⟨hu,heq⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hu,by omega⟩)
    have hbne : B.Nonempty := by
      obtain ⟨g,hg,_⟩ := hB
      have hm : 0 ∈ B.image g := hg ▸ mem_range.mpr (Nat.zero_lt_succ _)
      obtain ⟨u,hu,_⟩ := mem_image.mp hm
      exact ⟨u,hu⟩
    have low := ih B hB
    have bound := cone_bound G hI dis (filter_subset _ _) (filter_subset _ _)
      (fun i hi b hb => hcross i (mem_filter.mp hi).1 b (mem_filter.mp hb).1
        (by have := (mem_filter.mp hi).2; have := (mem_filter.mp hb).2; omega)) d
      (lt_of_lt_of_le (Nat.cast_pos.mpr (card_pos.mpr hbne)) low)
    have cnt := union ▸ card_union_of_disjoint dis
    exact le_trans (by exact_mod_cast le_of_eq cnt : (U.card : ℝ) ≤ I.card + B.card)
      ((add_le_add_right low (I.card : ℝ)).trans bound)

theorem join_sufficiency {k : ℕ} (hk : 1 ≤ k)
    (h : ∃ U : Finset (Fin n), (U.card : ℝ) = lambdaUp G (k-1) ∧ IsKJoin G k U) :
    lambdaUp G k = lambdaUp G (k-1) := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  obtain ⟨U, hcard, hU⟩ := h
  have low := join_bound (G := G) (j+1+1) U ((parts_iff (by omega)).mpr ((isKJoin_iff G).mp hU))
  have hmono := topOn_mono G (subset_univ U) (j+1+1)
  exact le_antisymm (lambda_step G j) ((hcard ▸ low).trans ((topOn_univ G (j+1)) ▸ hmono))

end HodgeAllK
