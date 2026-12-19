import Mathlib.Topology.MetricSpace.Snowflaking
import Mathlib.Topology.SmallInductiveDimension
import Mathlib.Topology.UnitInterval
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Metric Set Topology TopologicalSpace MeasureTheory
open scoped unitInterval

/-!
# Choquet's New Scottish Book Problem 4 (6 July 1946)

We exhibit a compact metric space of small inductive dimension one.
For every finite open cover of mesh less than 1/2, the sum of the squared
diameters of its relative frontiers is at least 1/2.
-/

noncomputable section
namespace Choquet4

private theorem dimReal : HasSmallInductiveDimensionLT ℝ 2 := by
  refine .succ 1 _ Real.isTopologicalBasis_Ioo_rat ?_
  intro U hU
  simp only [mem_iUnion, mem_singleton_iff] at hU
  obtain ⟨a,b,h,rfl⟩ := hU
  rw [frontier_Ioo (by exact_mod_cast h : (a : ℝ) < b)]
  let : Finite (↥({(a : ℝ), (b : ℝ)} : Set ℝ)) :=
    ((finite_singleton (b : ℝ)).insert (a : ℝ)).to_subtype
  apply hasSmallInductiveDimensionLT_one_iff.mpr
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.isOpen)
  intro x s hx _
  exact ⟨{x}, ⟨isClosed_discrete _,isOpen_discrete _⟩, mem_singleton x, singleton_subset_iff.mpr hx⟩

theorem dimI : smallInductiveDimension I = 1 := by
  have hu : HasSmallInductiveDimensionLT I 2 := by
    let := dimReal
    infer_instance
  have hl : ¬ HasSmallInductiveDimensionLT I 1 := by
    intro h
    obtain ⟨U,hU,h0,hsub⟩ :=
      (hasSmallInductiveDimensionLT_one_iff.mp h).exists_subset_of_mem_open
        (show (0 : I) ∈ Iio (1 : I) by change (0 : ℝ) < 1; norm_num) isOpen_Iio
    have hf : IsClopen U := hU
    have hone : (1 : I) ∈ U := hf.eq_univ ⟨0,h0⟩ ▸ mem_univ _
    exact lt_irrefl (1 : I) (hsub hone)
  simpa using smallInductiveDimension_eq 1 hu hl

abbrev S := Metric.Snowflaking I (1/2) (by norm_num) (by norm_num)
def e : S ≃ₜ I := Metric.Snowflaking.homeomorph
local instance : CompactSpace S := e.symm.compactSpace
def p (x : S) : ℝ := e x

theorem dist_sq (x y : S) : |p x - p y| = dist x y ^ 2 := by
  have h := Metric.Snowflaking.dist_ofSnowflaking_ofSnowflaking x y
  change dist (e x) (e y) = _ at h
  rw [Subtype.dist_eq, Real.dist_eq] at h
  norm_num [Real.rpow_two] at h
  exact h

private lemma cross {u s : Set S} (hu : IsOpen u) (hs : IsPreconnected s)
    {x y : S} (hx : x ∈ s) (hy : y ∈ s) (hxu : x ∈ u) (hyu : y ∉ u) :
    ∃ w ∈ s, w ∈ frontier u := by
  by_contra! h
  simp only [hu.frontier_eq, mem_sdiff, not_and, not_not] at h
  have hcover : s ⊆ u ∪ (closure u)ᶜ := by
    intro z hz
    by_cases hz' : z ∈ closure u
    · exact Or.inl (h z hz hz')
    · exact Or.inr hz'
  obtain ⟨w,_,hw,hc⟩ := hs u _ hu isClosed_closure.isOpen_compl hcover
    ⟨x,hx,hxu⟩ ⟨y,hy,fun h' => hyu (h y hy h')⟩
  exact hc (subset_closure hw)

def edges (u : Set S) := p '' frontier u
def hull (u : Set S) := Icc (sInf (edges u)) (sSup (edges u))

private theorem edges_compact (u : Set S) : IsCompact (edges u) :=
  isClosed_frontier.isCompact.image (continuous_subtype_val.comp e.continuous)

private theorem hull_length (u : Set S) :
    volume (hull u) ≤ ENNReal.ofReal (diam (frontier u) ^ 2) := by
  rw [hull, Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  rcases (edges u).eq_empty_or_nonempty with he | he
  · rw [he, Real.sInf_empty, Real.sSup_empty, sub_self]
    exact sq_nonneg _
  obtain ⟨a, ha, hpa⟩ := (edges_compact u).sSup_mem he
  obtain ⟨b, hb, hpb⟩ := (edges_compact u).sInf_mem he
  rw [← hpa, ← hpb]
  calc
    p a - p b ≤ |p a - p b| := le_abs_self _
    _ = dist a b ^ 2 := dist_sq a b
    _ ≤ _ := pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem isBounded_of_compactSpace ha hb) 2

private theorem center {u : Set S} (hu : IsOpen u) {ε : ℝ}
    (hsmall : diam u < ε) {x : S} (hx : x ∈ u)
    (h₀ : ε ^ 2 ≤ p x) (h₁ : p x ≤ 1 - ε ^ 2) : p x ∈ hull u := by
  have short (y : S) (hy : y ∈ u) : |p x - p y| < ε ^ 2 := by
    rw [dist_sq]
    exact pow_lt_pow_left₀ ((dist_le_diam_of_mem isBounded_of_compactSpace hx hy).trans_lt
      hsmall) dist_nonneg (by decide)
  have hzero : e.symm 0 ∉ u := by
    intro hy
    have h : p (e.symm 0) = 0 := by unfold p; rw [e.apply_symm_apply]; rfl
    linarith [(abs_lt.mp (short _ hy)).2]
  have hone : e.symm 1 ∉ u := by
    intro hy
    have h : p (e.symm 1) = 1 := by unfold p; rw [e.apply_symm_apply]; rfl
    linarith [(abs_lt.mp (short _ hy)).1]
  have h0 : (0 : I) ≤ e x := (e x).property.1
  have h1 : e x ≤ (1 : I) := (e x).property.2
  obtain ⟨a,⟨y,hy,rfl⟩,ha⟩ := cross hu
    (isPreconnected_Icc.image e.symm e.symm.continuous.continuousOn)
    ⟨e x, right_mem_Icc.mpr h0, e.symm_apply_apply x⟩
    ⟨0, left_mem_Icc.mpr h0, rfl⟩ hx hzero
  obtain ⟨b,⟨z,hz,rfl⟩,hb⟩ := cross hu
    (isPreconnected_Icc.image e.symm e.symm.continuous.continuousOn)
    ⟨e x, left_mem_Icc.mpr h1, e.symm_apply_apply x⟩
    ⟨1, right_mem_Icc.mpr h1, rfl⟩ hx hone
  constructor
  · refine (csInf_le (edges_compact u).bddBelow
      (show p (e.symm y) ∈ edges u from ⟨_,ha,rfl⟩)).trans ?_
    unfold p
    rw [e.apply_symm_apply]
    exact hy.2
  · refine le_trans ?_ (le_csSup (edges_compact u).bddAbove
      (show p (e.symm z) ∈ edges u from ⟨_,hb,rfl⟩))
    unfold p
    rw [e.apply_symm_apply]
    exact hz.1

/-- A quantitative obstruction for every mesh, including disconnected cover members. -/
theorem cover_bound {n : ℕ} (U : Fin n → Set S) (ε : ℝ)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (hs : ∀ i, diam (U i) < ε) :
    1 - 2 * ε ^ 2 ≤ ∑ i, diam (frontier (U i)) ^ 2 := by
  have hsub : Icc (ε ^ 2) (1 - ε ^ 2) ⊆ ⋃ i, hull (U i) := by
    intro t ht
    let a : I := ⟨t,(sq_nonneg ε).trans ht.1,ht.2.trans (sub_le_self _ (sq_nonneg ε))⟩
    obtain ⟨i, hi⟩ := hc (e.symm a)
    have hp : p (e.symm a) = t := by unfold p; rw [e.apply_symm_apply]
    refine mem_iUnion.mpr ⟨i,?_⟩
    rw [← hp]
    exact center (ho i) (hs i) hi (hp.symm ▸ ht.1) (hp.symm ▸ ht.2)
  have bound := (measure_mono (μ := volume) hsub).trans
    ((measure_iUnion_fintype_le volume _).trans
      (Finset.sum_le_sum (fun i _ => hull_length (U i))))
  rw [Real.volume_Icc, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at bound
  linarith

/-- Vanishing of Choquet's limiting cost, expressed by its open-cover criterion. -/
def Vanishes (X : Type) [MetricSpace X] : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ n : ℕ, ∃ U : Fin n → Set X,
    (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧ (∀ i, diam (U i) < ε) ∧
    ∑ i, diam (frontier (U i)) ^ 2 < δ

theorem counterexample : ∃ (X : Type) (_ : MetricSpace X),
    CompactSpace X ∧ smallInductiveDimension X = 1 ∧ ¬ Vanishes X := by
  refine ⟨S, inferInstance, inferInstance, e.smallInductiveDimension_congr.trans dimI, ?_⟩
  intro h
  obtain ⟨n,U,ho,hc,hs,hcost⟩ := h (1/2) (1/2) (by norm_num) (by norm_num)
  linarith [cover_bound U _ ho hc hs]

#print axioms counterexample
end Choquet4
