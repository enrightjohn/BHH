import BHHLean.MST
import BHHLean.TourGeom

/-!
# Random Euclidean MST (Track M), definitions: connected edge sets (R1 §2.0, §5 `Defs`)

SKELETON.  `Pt = ℝ × ℝ` with `euclidDist` (NOT the sup metric).  For a finite index type `ι` and
`F : Finset (Sym2 ι)` call `F` *connected* (`IsConnEdges`) if `SimpleGraph.fromEdgeSet F` is
preconnected (vacuous for `ι` empty).  `mstOn x` is the minimum weight of a connected edge set, so
every surgery in `Link`/`Delete`/`Cells` needs only "the new edge set is connected" plus a weight
estimate; no `IsTree` API.  **M0** (`mstOn_eq_mstE`) bridges to the existing tree-based
`mstWeight` of `MST.lean`; `mstE` is the object of the final theorem.

Proved here: nonnegativity, `mstOn ≤ weight`, singleton `= 0`, attainment, the glue from `MST.lean`
(`mstE ≤ tour ≤ 2 mstE`).  Sorry: M0, reindexing, scaling/translation, measurability.
-/

open Classical MeasureTheory

namespace BHHLean

noncomputable section

/-- Euclidean edge length `|x u - x v|` of the unordered pair `s(u, v)`. -/
def edgeLen {ι : Type*} (x : ι → Pt) : Sym2 ι → ℝ :=
  Sym2.lift ⟨fun u v => euclidDist (x u) (x v), fun _ _ => euclidDist_comm _ _⟩

@[simp] lemma edgeLen_mk {ι : Type*} (x : ι → Pt) (u v : ι) :
    edgeLen x s(u, v) = euclidDist (x u) (x v) := rfl

lemma edgeLen_nonneg {ι : Type*} (x : ι → Pt) (e : Sym2 ι) : 0 ≤ edgeLen x e := by
  induction e using Sym2.ind with
  | _ u v => exact euclidDist_nonneg _ _

/-- `F` is *connected*: any two indices are joined by a path in `fromEdgeSet F` (loops `s(a,a)` are
dropped by `fromEdgeSet`, harmless: weight `0`).  Vacuous for `ι` empty. -/
def IsConnEdges {ι : Type*} (F : Finset (Sym2 ι)) : Prop :=
  (SimpleGraph.fromEdgeSet (F : Set (Sym2 ι))).Preconnected

/-- Total weight `∑_{e ∈ F} |e|` of an edge set. -/
def connWeight {ι : Type*} (x : ι → Pt) (F : Finset (Sym2 ι)) : ℝ := ∑ e ∈ F, edgeLen x e

/-- Weight of a minimum connected edge set on the points `x` (R1 §2.0): the Euclidean MST weight,
indexed by an arbitrary finite type `ι` (cells are subtypes). -/
def mstOn {ι : Type*} [Fintype ι] (x : ι → Pt) : ℝ :=
  ⨅ F : {F : Finset (Sym2 ι) // IsConnEdges F}, connWeight x F.1

/-- MST weight of `x : Fin n → Pt`, in the Euclidean plane (`toE`), via the tree-based `mstWeight`
of `MST.lean`.  This is the functional of the final theorem. -/
def mstE {n : ℕ} (x : Fin n → Pt) : ℝ := mstWeight (fun i => toE (x i))

lemma connWeight_nonneg {ι : Type*} (x : ι → Pt) (F : Finset (Sym2 ι)) : 0 ≤ connWeight x F :=
  Finset.sum_nonneg fun e _ => edgeLen_nonneg x e

lemma mstOn_nonneg {ι : Type*} [Fintype ι] (x : ι → Pt) : 0 ≤ mstOn x :=
  Real.iInf_nonneg fun F => connWeight_nonneg x F.1

/-- Any connected edge set bounds `mstOn` from above. -/
lemma mstOn_le_connWeight {ι : Type*} [Fintype ι] (x : ι → Pt) {F : Finset (Sym2 ι)}
    (hF : IsConnEdges F) : mstOn x ≤ connWeight x F :=
  ciInf_le (⟨0, by rintro _ ⟨G, rfl⟩; exact connWeight_nonneg x G.1⟩ :
    BddBelow (Set.range fun G : {F : Finset (Sym2 ι) // IsConnEdges F} => connWeight x G.1))
    ⟨F, hF⟩

lemma isConnEdges_of_subsingleton {ι : Type*} [Subsingleton ι] (F : Finset (Sym2 ι)) :
    IsConnEdges F := fun u v => by rw [Subsingleton.elim u v]

/-- `mstOn x = 0` for at most one point (empty edge set is connected). -/
lemma mstOn_of_subsingleton {ι : Type*} [Fintype ι] [Subsingleton ι] (x : ι → Pt) :
    mstOn x = 0 := by
  refine le_antisymm ?_ (mstOn_nonneg x)
  have := mstOn_le_connWeight x (isConnEdges_of_subsingleton (∅ : Finset (Sym2 ι)))
  simpa [connWeight] using this

/-- The minimum over connected edge sets is attained (finitely many edge sets). -/
lemma exists_isConnEdges_eq_mstOn {ι : Type*} [Fintype ι] (x : ι → Pt) :
    ∃ F : Finset (Sym2 ι), IsConnEdges F ∧ connWeight x F = mstOn x := by
  have hne : Nonempty {F : Finset (Sym2 ι) // IsConnEdges F} := ⟨⟨Finset.univ, fun u v => by
    by_cases h : u = v
    · rw [h]
    · exact SimpleGraph.Adj.reachable (by simp [h])⟩⟩
  obtain ⟨F, hF⟩ := exists_eq_ciInf_of_finite
    (f := fun G : {F : Finset (Sym2 ι) // IsConnEdges F} => connWeight x G.1)
  exact ⟨F.1, F.2, hF⟩

/-- **M0 (bridge).** For every `n` (including `0`, `1`) the connected-edge-set minimum equals the
tree-based `mstWeight` in `EuclideanSpace ℝ (Fin 2)`.  `≥`: a connected graph contains a spanning
tree (`Connected.exists_isTree_le`) of smaller weight; `≤`: trees are connected.  `n = 0`: both `0`. -/
theorem mstOn_eq_mstE {n : ℕ} (x : Fin n → Pt) : mstOn x = mstE x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : mstOn x = 0 := mstOn_of_subsingleton x
    have h2 : mstE x = 0 := by
      unfold mstE mstWeight
      have : IsEmpty {G : SimpleGraph (Fin 0) // G.IsTree} :=
        ⟨fun T => by
          have := T.2.1.nonempty
          exact (this.elim fun i => i.elim0)⟩
      exact Real.iInf_of_isEmpty _
    rw [h1, h2]
  · apply le_antisymm
    · obtain ⟨G, hG, hw⟩ := exists_isTree_treeWeight_eq_mstWeight (X := EuclideanSpace ℝ (Fin 2))
        hn (fun i => toE (x i))
      have hc : IsConnEdges G.edgeFinset := by
        unfold IsConnEdges
        have : SimpleGraph.fromEdgeSet ((G.edgeFinset : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
            = G := by simp
        rw [this]; exact hG.1.preconnected
      have := mstOn_le_connWeight x hc
      have he : connWeight x G.edgeFinset = treeWeight (fun i => toE (x i)) G := by
        unfold connWeight treeWeight
        refine Finset.sum_congr rfl fun e _ => ?_
        induction e using Sym2.ind with
        | _ u v => simp [edgeDist_mk, euclidDist_eq_dist_toE]
      unfold mstE; rw [← hw, ← he]; exact this
    · obtain ⟨F, hF, hw⟩ := exists_isConnEdges_eq_mstOn x
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have hconn : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))).Connected :=
        ⟨hF⟩
      obtain ⟨T, hle, hT⟩ := hconn.exists_isTree_le
      have hsub : T.edgeFinset ⊆ F := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        have := SimpleGraph.edgeSet_mono hle he
        rw [SimpleGraph.edgeSet_fromEdgeSet] at this
        exact_mod_cast this.1
      have h1 : treeWeight (fun i => toE (x i)) T ≤ connWeight x F := by
        unfold treeWeight connWeight
        calc ∑ e ∈ T.edgeFinset, edgeDist (fun i => toE (x i)) e
            = ∑ e ∈ T.edgeFinset, edgeLen x e := by
              refine Finset.sum_congr rfl fun e _ => ?_
              induction e using Sym2.ind with
              | _ u v => simp [edgeDist_mk, euclidDist_eq_dist_toE]
          _ ≤ ∑ e ∈ F, edgeLen x e :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => edgeLen_nonneg x e
      unfold mstE
      rw [← hw]
      exact (mstWeight_le_treeWeight _ hT).trans h1

/-- `mstE` vanishes for at most one point. -/
lemma mstE_of_le_one {n : ℕ} (hn : n ≤ 1) (x : Fin n → Pt) : mstE x = 0 := by
  have : Subsingleton (Fin n) := by
    interval_cases n <;> infer_instance
  rw [← mstOn_eq_mstE]; exact mstOn_of_subsingleton x

lemma mstE_nonneg {n : ℕ} (x : Fin n → Pt) : 0 ≤ mstE x := mstWeight_nonneg _

/-- `MST ≤ OPT` (`MST.lean`, T1/T3). -/
theorem mstE_le_euclidTourLength {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Pt) :
    mstE x ≤ euclidTourLength x :=
  (euclidTourLength_le_two_mul_mstWeight hn x).1

/-- `OPT ≤ 2 MST` (`MST.lean`, T2/T3). -/
theorem euclidTourLength_le_two_mul_mstE {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Pt) :
    euclidTourLength x ≤ 2 * mstE x :=
  (euclidTourLength_le_two_mul_mstWeight hn x).2

/-- The trivial bound `MST ≤ n √2` on the unit square (`MST ≤ OPT ≤ n √2`). -/
theorem mstE_le_mul_sqrt_two {n : ℕ} (x : Fin n → Pt) (hx : ∀ i, x i ∈ unitSquare) :
    mstE x ≤ n * Real.sqrt 2 := by
  rcases le_or_gt 2 n with hn | hn
  · exact (mstE_le_euclidTourLength hn x).trans (euclidTourLength_le_mul_sqrt_two x hx)
  · rw [mstE_of_le_one (by omega)]; positivity

lemma mstOn_le_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (x : κ → Pt) :
    mstOn x ≤ mstOn (x ∘ e) := by
  obtain ⟨F, hF, hw⟩ := exists_isConnEdges_eq_mstOn (x ∘ e)
  have hc : IsConnEdges (F.image (Sym2.map e)) := by
    intro a b
    have hab : (SimpleGraph.fromEdgeSet (F : Set (Sym2 ι))).Reachable (e.symm a) (e.symm b) :=
      hF _ _
    have hadj : ∀ {u v : ι}, (SimpleGraph.fromEdgeSet (F : Set (Sym2 ι))).Adj u v →
        (SimpleGraph.fromEdgeSet ((F.image (Sym2.map e) : Finset (Sym2 κ)) : Set (Sym2 κ))).Adj
          (e u) (e v) := by
      intro u v h
      rw [SimpleGraph.fromEdgeSet_adj] at h ⊢
      refine ⟨?_, fun h' => h.2 (e.injective h')⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨_, h.1, by simp⟩
    have := hab.map (⟨e, hadj⟩ : SimpleGraph.fromEdgeSet (F : Set (Sym2 ι)) →g
      SimpleGraph.fromEdgeSet ((F.image (Sym2.map e) : Finset (Sym2 κ)) : Set (Sym2 κ)))
    simpa using this
  have hw' : connWeight x (F.image (Sym2.map e)) = connWeight (x ∘ e) F := by
    unfold connWeight
    rw [Finset.sum_image (fun a _ b _ h => Sym2.map.injective e.injective h)]
    refine Finset.sum_congr rfl fun f _ => ?_
    induction f using Sym2.ind with
    | _ u v => simp
  rw [← hw, ← hw']
  exact mstOn_le_connWeight x hc

/-- Reindexing by an equivalence does not change `mstOn` (map edges by `Sym2.map`). -/
theorem mstOn_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (x : κ → Pt) :
    mstOn (x ∘ e) = mstOn x := by
  apply le_antisymm
  · have := mstOn_le_comp_equiv e.symm (x ∘ e)
    have h2 : (x ∘ e) ∘ e.symm = x := by funext i; simp
    rwa [h2] at this
  · exact mstOn_le_comp_equiv e x

/-- Scaling: `mstOn (s • x) = s * mstOn x` for `s ≥ 0` (edge lengths scale). -/
theorem mstOn_smul {ι : Type*} [Fintype ι] (s : ℝ) (hs : 0 ≤ s) (x : ι → Pt) :
    mstOn (fun i => s • x i) = s * mstOn x := by
  have hl : ∀ e : Sym2 ι, edgeLen (fun i => s • x i) e = s * edgeLen x e := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [edgeLen_mk, euclidDist, sqDist, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [show (s * (x u).1 - s * (x v).1) ^ 2 + (s * (x u).2 - s * (x v).2) ^ 2
          = s ^ 2 * ((x u).1 - (x v).1) ^ 2 + s ^ 2 * ((x u).2 - (x v).2) ^ 2 by ring,
        ← mul_add, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]
  unfold mstOn
  rw [Real.mul_iInf_of_nonneg hs]
  refine iInf_congr fun F => ?_
  unfold connWeight
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => hl e

/-- Translation invariance of `mstOn`. -/
theorem mstOn_translate {ι : Type*} [Fintype ι] (v : Pt) (x : ι → Pt) :
    mstOn (fun i => x i + v) = mstOn x := by
  have hl : ∀ e : Sym2 ι, edgeLen (fun i => x i + v) e = edgeLen x e := by
    intro e
    induction e using Sym2.ind with
    | _ u w =>
      simp only [edgeLen_mk, euclidDist, sqDist, Prod.fst_add, Prod.snd_add]
      congr 1; ring
  unfold mstOn connWeight
  simp only [hl]

/-- `mstOn` is measurable (finite `iInf` of finite sums of continuous functions). -/
theorem measurable_mstOn (ι : Type*) [Fintype ι] : Measurable (fun z : ι → Pt => mstOn z) := by
  have hl : ∀ e : Sym2 ι, Measurable (fun z : ι → Pt => edgeLen z e) := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [edgeLen_mk, euclidDist, sqDist]
      have : Continuous (fun z : ι → Pt =>
          Real.sqrt (((z u).1 - (z v).1) ^ 2 + ((z u).2 - (z v).2) ^ 2)) := by fun_prop
      exact this.measurable
  have hc : ∀ F : Finset (Sym2 ι), Measurable (fun z : ι → Pt => connWeight z F) := fun F =>
    Finset.measurable_sum _ fun e _ => hl e
  unfold mstOn
  exact Measurable.iInf fun F => hc F.1

/-- `MST ≤ card ι · √2` on the unit square, for any finite index type (reindex to `Fin`). -/
theorem mstOn_le_mul_sqrt_two {ι : Type*} [Fintype ι] (x : ι → Pt) (hx : ∀ i, x i ∈ unitSquare) :
    mstOn x ≤ Fintype.card ι * Real.sqrt 2 := by
  let e := Fintype.equivFin ι
  have h := mstOn_comp_equiv e.symm x
  rw [← h, mstOn_eq_mstE]
  exact mstE_le_mul_sqrt_two _ fun k => hx _

theorem measurable_mstE (n : ℕ) : Measurable (fun x : Fin n → Pt => mstE x) := by
  have : (fun x : Fin n → Pt => mstE x) = fun x => mstOn x := funext fun x => (mstOn_eq_mstE x).symm
  rw [this]; exact measurable_mstOn _

end

end BHHLean
