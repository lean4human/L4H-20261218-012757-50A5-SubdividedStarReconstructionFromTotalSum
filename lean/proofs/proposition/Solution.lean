-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.Graph.DaillyReconstruction.LiteralSum
import Mathlib.Combinatorics.SimpleGraph.Metric

open D5.S3.Combinatorics.Graph.DaillyReconstruction
open SimpleGraph
open scoped BigOperators Classical

private abbrev Dailly50A5.lengths (k ell : ℕ) : Fin 3 → ℕ := ![1, k, ell]

-- The target uses this powerset Fintype and these classical decisions.
private noncomputable def Dailly50A5.total {V Symbol : Type} [Fintype V]
    (G : SimpleGraph V) (label : V → Symbol) (symbol : Symbol) : ℕ := by
  classical
  exact ∑ U ∈ Finset.univ.filter
    (fun U : Finset V => (G.induce (U : Set V)).Connected),
    ∑ v ∈ U, if label v = symbol then 1 else 0

private noncomputable def Dailly50A5.marked {V : Type} (r v : V) : Fin 2 := by
  classical
  exact if v = r then 1 else 0

private theorem Dailly50A5.marked_eq_one {V : Type} (r v : V) :
    Dailly50A5.marked r v = 1 ↔ v = r := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  by_cases h : v = r <;> simp [Dailly50A5.marked, h, h01]

private theorem Dailly50A5.marked_count {V : Type} [Fintype V]
    (G : SimpleGraph V) (r : V) :
    Dailly50A5.total G (Dailly50A5.marked r) 1 = (connectedThrough G r).card := by
  classical
  have perSet (U : Finset V) :
      (∑ v ∈ U, @ite ℕ (Dailly50A5.marked r v = 1) (Classical.propDecidable _) 1 0) =
        if r ∈ U then 1 else 0 := by
    by_cases hr : r ∈ U
    · rw [if_pos hr]
      calc
        _ = @ite ℕ (Dailly50A5.marked r r = 1) (Classical.propDecidable _) 1 0 := by
          apply Finset.sum_eq_single_of_mem r hr
          intro v _ hvr
          exact if_neg (fun hv => hvr ((Dailly50A5.marked_eq_one r v).mp hv))
        _ = 1 := if_pos ((Dailly50A5.marked_eq_one r r).mpr rfl)
    · rw [if_neg hr]
      apply Finset.sum_eq_zero
      intro v hv
      apply if_neg
      intro h
      have hvr := (Dailly50A5.marked_eq_one r v).mp h
      exact hr (by simpa only [hvr] using hv)
  unfold Dailly50A5.total connectedThrough
  simp_rw [perSet]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]
  apply congrArg Finset.card
  ext U
  simp [and_comm]

private theorem Dailly50A5.two_symbols (s : Fin 2) : s = 0 ∨ s = 1 := by
  have hs := s.isLt
  by_cases h : s.val = 0
  · exact Or.inl (Fin.ext h)
  · refine Or.inr (Fin.ext ?_)
    change s.val = 1
    omega

private theorem Dailly50A5.total_add {V : Type} [Fintype V]
    (G : SimpleGraph V) (label : V → Fin 2) :
    Dailly50A5.total G label 1 + Dailly50A5.total G label 0 =
      ∑ U ∈ Finset.univ.filter
        (fun U : Finset V => (G.induce (U : Set V)).Connected), U.card := by
  classical
  unfold Dailly50A5.total
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro U _
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro v _
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := Ne.symm h01
  rcases Dailly50A5.two_symbols (label v) with h | h <;> simp [h, h01, h10]

private theorem Dailly50A5.long_arm_count (k ell : ℕ)
    (i : Fin (Dailly50A5.lengths k ell 2)) :
    Dailly50A5.total (spider (Dailly50A5.lengths k ell)) (Dailly50A5.marked (arm 2 i)) 1 =
      (i.val + 1 + 2 * (k + 1)) * (ell - i.val) := by
  have hErase : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  have hProduct :
      (∏ b ∈ Finset.univ.erase (2 : Fin 3), (Dailly50A5.lengths k ell b + 1)) =
        2 * (k + 1) := by
    rw [hErase, Finset.prod_insert (by decide), Finset.prod_singleton] <;> rfl
  rw [Dailly50A5.marked_count, ← printedSumComposition_singleA_eq_card,
    printedSumComposition_singleA_arm, hProduct] <;> rfl

private def Dailly50A5.depth {L : Fin 3 → ℕ} : Vertex L → ℕ
  | none => 0
  | some p => p.2.val + 1

private theorem Dailly50A5.degree_center {L : Fin 3 → ℕ} (positive : ∀ a, 0 < L a) :
    (spider L).degree none = 3 := by
  classical
  let first : Fin 3 ↪ Vertex L :=
    ⟨fun a => arm a ⟨0, positive a⟩, fun _ _ h => congrArg Sigma.fst (Option.some.inj h)⟩
  have hN : (spider L).neighborFinset none = Finset.univ.map first := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_map, Finset.mem_univ, true_and]
    obtain _ | ⟨a, j⟩ := v
    · change False ↔ ∃ b, first b = none
      simp [first, arm]
    · change j.val = 0 ↔ ∃ b, first b = some ⟨a, j⟩
      constructor
      · intro hj
        refine ⟨a, ?_⟩
        have he : j = ⟨0, positive a⟩ := Fin.ext hj
        subst j
        rfl
      · rintro ⟨b, he⟩
        exact (congrArg (fun p : Σ a, Fin (L a) => p.2.val) (Option.some.inj he)).symm
  rw [← card_neighborFinset_eq_degree, hN, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem Dailly50A5.degree_arm_le {L : Fin 3 → ℕ} (a : Fin 3) (j : Fin (L a)) :
    (spider L).degree (arm a j) ≤ 2 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  refine (Finset.card_le_card_of_injOn
    (s := (spider L).neighborFinset (arm a j))
    (t := ({j.val, j.val + 2} : Finset ℕ)) Dailly50A5.depth ?_ ?_).trans Finset.card_le_two
  · intro v hv
    change v ∈ (spider L).neighborFinset (arm a j) at hv
    rw [mem_neighborFinset] at hv
    change Dailly50A5.depth v ∈ ({j.val, j.val + 2} : Finset ℕ)
    rw [Finset.mem_insert, Finset.mem_singleton]
    obtain _ | ⟨b, p⟩ := v
    · change j.val = 0 at hv
      exact Or.inl hv.symm
    · change a = b ∧ (j.val + 1 = p.val ∨ p.val + 1 = j.val) at hv
      change p.val + 1 = j.val ∨ p.val + 1 = j.val + 2
      rcases hv.2 with h | h
      · exact Or.inr (by omega)
      · exact Or.inl h
  · intro u hu v hv hDepth
    change u ∈ (spider L).neighborFinset (arm a j) at hu
    change v ∈ (spider L).neighborFinset (arm a j) at hv
    rw [mem_neighborFinset] at hu hv
    obtain _ | ⟨b, p⟩ := u <;> obtain _ | ⟨d, q⟩ := v
    · rfl
    · change 0 = q.val + 1 at hDepth
      omega
    · change p.val + 1 = 0 at hDepth
      omega
    · change a = b ∧ (j.val + 1 = p.val ∨ p.val + 1 = j.val) at hu
      change a = d ∧ (j.val + 1 = q.val ∨ q.val + 1 = j.val) at hv
      have hb := hu.1
      have hd := hv.1
      subst b
      subst d
      have hpq : p = q := Fin.ext (by
        change p.val + 1 = q.val + 1 at hDepth
        omega)
      subst q
      rfl

private theorem Dailly50A5.center_fixed {L : Fin 3 → ℕ} (positive : ∀ a, 0 < L a)
    (e : spider L ≃g spider L) : e none = none := by
  classical
  have unique (v : Vertex L) (hv : (spider L).degree v = 3) : v = none := by
    obtain _ | ⟨a, j⟩ := v
    · rfl
    · have h := Dailly50A5.degree_arm_le a j
      change (spider L).degree (arm a j) = 3 at hv
      omega
  exact unique _ ((e.degree_eq none).trans (Dailly50A5.degree_center positive))

private theorem Dailly50A5.depth_step {L : Fin 3 → ℕ} {u v : Vertex L}
    (h : (spider L).Adj u v) : Dailly50A5.depth v ≤ Dailly50A5.depth u + 1 := by
  obtain _ | ⟨a, i⟩ := u <;> obtain _ | ⟨b, j⟩ := v
  · exact Nat.zero_le _
  · change j.val = 0 at h
    change j.val + 1 ≤ 0 + 1
    omega
  · exact Nat.zero_le _
  · change a = b ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) at h
    change j.val + 1 ≤ i.val + 1 + 1
    rcases h.2 with h | h <;> omega

private theorem Dailly50A5.depth_le_walk {L : Fin 3 → ℕ} {u v : Vertex L}
    (p : (spider L).Walk u v) : Dailly50A5.depth v ≤ Dailly50A5.depth u + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have hStep := Dailly50A5.depth_step h
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem Dailly50A5.walk_to_arm {L : Fin 3 → ℕ} (a : Fin 3) (n : ℕ) (hn : n < L a) :
    ∃ p : (spider L).Walk none (arm a ⟨n, hn⟩), p.length = n + 1 := by
  induction n with
  | zero =>
    have h : (spider L).Adj none (arm a ⟨0, hn⟩) := by
      change 0 = 0
      rfl
    exact ⟨.cons h .nil, rfl⟩
  | succ n ih =>
    have hn' : n < L a := by omega
    obtain ⟨p, hp⟩ := ih hn'
    have h : (spider L).Adj (arm a ⟨n, hn'⟩) (arm a ⟨n + 1, hn⟩) := by
      change a = a ∧ (n + 1 = n + 1 ∨ (n + 1) + 1 = n)
      exact ⟨rfl, Or.inl rfl⟩
    exact ⟨p.concat h, by rw [SimpleGraph.Walk.length_concat, hp]⟩

private theorem Dailly50A5.dist_arm {L : Fin 3 → ℕ} (a : Fin 3) (j : Fin (L a)) :
    (spider L).dist none (arm a j) = j.val + 1 := by
  obtain ⟨n, hn⟩ := j
  obtain ⟨p, hp⟩ := Dailly50A5.walk_to_arm (L := L) a n hn
  obtain ⟨s, hs⟩ := p.reachable.exists_walk_length_eq_dist
  have lower := Dailly50A5.depth_le_walk s
  change n + 1 ≤ 0 + s.length at lower
  rw [hs, Nat.zero_add] at lower
  have upper := SimpleGraph.dist_le p
  rw [hp] at upper
  exact Nat.le_antisymm upper lower

private theorem Dailly50A5.counterexample (k ell : ℕ) (hk : 1 < k)
    (hell : 2 * (k + 1) + 1 < ell) :
    ∃ label₁ label₂ : Vertex (Dailly50A5.lengths k ell) → Fin 2,
      Dailly50A5.total (spider (Dailly50A5.lengths k ell)) label₁ =
        Dailly50A5.total (spider (Dailly50A5.lengths k ell)) label₂ ∧
      ¬ ∃ e : spider (Dailly50A5.lengths k ell) ≃g spider (Dailly50A5.lengths k ell),
        ∀ v, label₁ v = label₂ (e v) := by
  let c := 2 * (k + 1)
  change c + 1 < ell at hell
  let L := Dailly50A5.lengths k ell
  let i : Fin (L 2) := ⟨0, by change 0 < ell; omega⟩
  let j : Fin (L 2) := ⟨ell - c - 1, by change ell - c - 1 < ell; omega⟩
  let v : Vertex L := arm 2 i
  let w : Vertex L := arm 2 j
  refine ⟨Dailly50A5.marked v, Dailly50A5.marked w, ?_, ?_⟩
  · have hFirst := Dailly50A5.long_arm_count k ell i
    change Dailly50A5.total (spider L) (Dailly50A5.marked v) 1 = (1 + c) * ell at hFirst
    have hSecond := Dailly50A5.long_arm_count k ell j
    change Dailly50A5.total (spider L) (Dailly50A5.marked w) 1 =
      (ell - c - 1 + 1 + c) * (ell - (ell - c - 1)) at hSecond
    have hLeft : ell - c - 1 + 1 + c = ell := by omega
    have hRight : ell - (ell - c - 1) = 1 + c := by omega
    rw [hLeft, hRight, Nat.mul_comm ell (1 + c)] at hSecond
    have hOne := hFirst.trans hSecond.symm
    have hSum := (Dailly50A5.total_add (spider L) (Dailly50A5.marked v)).trans
      (Dailly50A5.total_add (spider L) (Dailly50A5.marked w)).symm
    rw [hOne] at hSum
    have hZero := Nat.add_left_cancel hSum
    funext s
    rcases Dailly50A5.two_symbols s with rfl | rfl
    · exact hZero
    · exact hOne
  · rintro ⟨e, he⟩
    have hPositive : ∀ a, 0 < L a := by
      intro a
      have ha : a = 0 ∨ a = 1 ∨ a = 2 := by
        have h := a.isLt
        by_cases h0 : a.val = 0
        · exact Or.inl (Fin.ext h0)
        · by_cases h1 : a.val = 1
          · exact Or.inr (Or.inl (Fin.ext h1))
          · exact Or.inr (Or.inr (Fin.ext (by change a.val = 2; omega)))
      rcases ha with rfl | rfl | rfl
      · change 0 < 1
        omega
      · change 0 < k
        omega
      · change 0 < ell
        omega
    have hCenter := Dailly50A5.center_fixed hPositive e
    have hMaps : e v = w := (Dailly50A5.marked_eq_one w (e v)).mp
      ((he v).symm.trans ((Dailly50A5.marked_eq_one v v).mpr rfl))
    have hFirst : (spider L).dist none v = 1 := Dailly50A5.dist_arm 2 i
    have hSecond : (spider L).dist none w = ell - c - 1 + 1 := Dailly50A5.dist_arm 2 j
    have hEdge := e.map_adj_iff.mpr (SimpleGraph.dist_eq_one_iff_adj.mp hFirst)
    rw [hCenter, hMaps] at hEdge
    have hDistance : (spider L).dist none w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hEdge
    rw [hSecond] at hDistance
    omega

-- Name the literal graph from the frozen proposition.
private abbrev Dailly50A5.targetSpider (lengths : Fin 3 → ℕ) : SimpleGraph (Vertex lengths) :=
  { Adj := fun u v => match u, v with
      | none, none => False
      | none, some q => q.2.val = 0
      | some p, none => p.2.val = 0
      | some p, some q => p.1 = q.1 ∧
          (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)
    symm := by
      constructor
      intro u v h
      cases u <;> cases v
      · exact h
      · exact h
      · exact h
      · exact ⟨h.1.symm, h.2.symm⟩
    loopless := by
      constructor
      intro u h
      obtain _ | ⟨a, j⟩ := u
      · exact h
      · change a = a ∧ (j.val + 1 = j.val ∨ j.val + 1 = j.val) at h
        omega }

private theorem Dailly50A5.targetSpider_eq (lengths : Fin 3 → ℕ) :
    Dailly50A5.targetSpider lengths = spider lengths := by
  apply SimpleGraph.adj_inj.mp
  funext u v
  cases u <;> cases v <;> rfl

private def Dailly50A5.Reconstructs {V : Type} [Fintype V] (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∀ label₁ label₂ : V → Fin q,
    Dailly50A5.total G label₁ = Dailly50A5.total G label₂ →
    ∃ e : SimpleGraph.Iso G G, ∀ v, label₁ v = label₂ (e v)

private theorem Dailly50A5.disproof_at (k ell : ℕ) (hk : 1 < k)
    (hell : 2 * (k + 1) + 1 < ell) :
    ¬ Dailly50A5.Reconstructs (Dailly50A5.targetSpider (Dailly50A5.lengths k ell)) 2 := by
  have hUpstream : ¬ Dailly50A5.Reconstructs (spider (Dailly50A5.lengths k ell)) 2 := by
    intro hReconstruct
    obtain ⟨label₁, label₂, hEqual, hNoIso⟩ := Dailly50A5.counterexample k ell hk hell
    exact hNoIso (hReconstruct label₁ label₂ hEqual)
  exact Eq.mpr
    (congrArg (fun G : SimpleGraph (Vertex (Dailly50A5.lengths k ell)) =>
      ¬ Dailly50A5.Reconstructs G 2)
      (Dailly50A5.targetSpider_eq (Dailly50A5.lengths k ell))) hUpstream

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  obtain ⟨k, hk, hBound⟩ := h
  obtain ⟨ell, hell, hReconstruct⟩ := hBound (2 * (k + 1) + 1)
  apply Dailly50A5.disproof_at k ell hk hell
  unfold Dailly50A5.Reconstructs Dailly50A5.total
  exact hReconstruct 2 le_rfl
