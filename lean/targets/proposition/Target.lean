import Mathlib

/-- The additive value of a set `S` of goods for agent `i`. -/
def goodsValue {n m : ℕ} (v : Fin n → Fin m → ℝ) (i : Fin n) (S : Finset (Fin m)) : ℝ :=
  ∑ g ∈ S, v i g

/-- The bundle of agent `i` under a partial allocation `X`, which sends each good to one agent
or to the pool (`none`). -/
def partBundle {n m : ℕ} (X : Fin m → Option (Fin n)) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun g => X g = some i)

/-- The Nash welfare of a partial allocation: the product of the values of the bundles. -/
def nashProduct {n m : ℕ} (v : Fin n → Fin m → ℝ) (X : Fin m → Option (Fin n)) : ℝ :=
  ∏ i, goodsValue v i (partBundle X i)

/-- The penalized Nash welfare with penalty `γ` (Section 3.1): the product over agents of the
value of the bundle divided by `γ` raised to the bundle size minus one. -/
noncomputable def penalizedNashWelfare {n m : ℕ} (γ : ℝ) (v : Fin n → Fin m → ℝ)
    (X : Fin m → Option (Fin n)) : ℝ :=
  ∏ i, goodsValue v i (partBundle X i) / γ ^ ((partBundle X i).card - 1)

/-- A singleton allocation gives every agent exactly one good. -/
def IsSingletonAllocation {n m : ℕ} (X : Fin m → Option (Fin n)) : Prop :=
  ∀ i : Fin n, (partBundle X i).card = 1

/-- A singleton allocation of maximum Nash welfare among all singleton allocations. -/
def IsMaxNashSingleton {n m : ℕ} (v : Fin n → Fin m → ℝ) (X : Fin m → Option (Fin n)) : Prop :=
  IsSingletonAllocation X ∧
    ∀ Y : Fin m → Option (Fin n), IsSingletonAllocation Y → nashProduct v Y ≤ nashProduct v X

/-- The permitted operations of the local search (Section 3.1): `Add` gives a good of the pool
to an agent, `Drop` returns a good to the pool from a bundle with at least two goods, and `Move`
transfers a good from a bundle with at least two goods to another agent. -/
def IsPermittedOperation {n m : ℕ} (X Y : Fin m → Option (Fin n)) : Prop :=
  (∃ i : Fin n, ∃ g : Fin m, X g = none ∧ Y = Function.update X g (some i)) ∨
  (∃ j : Fin n, ∃ g : Fin m, X g = some j ∧ 2 ≤ (partBundle X j).card ∧
      Y = Function.update X g none) ∨
  (∃ j i : Fin n, ∃ g : Fin m, i ≠ j ∧ X g = some j ∧ 2 ≤ (partBundle X j).card ∧
      Y = Function.update X g (some i))

/-- A step of the local search of Algorithm 2: a permitted operation that strictly increases
the penalized Nash welfare. -/
def IsImprovingStep {n m : ℕ} (γ : ℝ) (v : Fin n → Fin m → ℝ)
    (X Y : Fin m → Option (Fin n)) : Prop :=
  IsPermittedOperation X Y ∧ penalizedNashWelfare γ v X < penalizedNashWelfare γ v Y

/-- A local optimum: a positive partial allocation for which no permitted operation strictly
increases the penalized Nash welfare. -/
def IsLocalOptimum {n m : ℕ} (γ : ℝ) (v : Fin n → Fin m → ℝ) (X : Fin m → Option (Fin n)) :
    Prop :=
  (∀ i : Fin n, 0 < goodsValue v i (partBundle X i)) ∧
    ∀ Y : Fin m → Option (Fin n), ¬ IsImprovingStep γ v X Y

/-- Agent `i` envies agent `j` under `X`: an edge from `i` to `j` of the envy graph. -/
def Envies {n m : ℕ} (v : Fin n → Fin m → ℝ) (X : Fin m → Option (Fin n)) (i j : Fin n) :
    Prop :=
  goodsValue v i (partBundle X i) < goodsValue v i (partBundle X j)

/-- A rotation along a directed cycle of the envy graph, given by a cyclic permutation `σ`
that hands the bundle of each moved agent `j` to `σ j`, who envies `j`. -/
def IsEnvyCycleRotation {n m : ℕ} (v : Fin n → Fin m → ℝ) (X : Fin m → Option (Fin n))
    (σ : Equiv.Perm (Fin n)) : Prop :=
  σ.IsCycle ∧ ∀ j : Fin n, σ j ≠ j → Envies v X (σ j) j

/-- A source of the envy graph: an agent whom no agent envies. -/
def IsSource {n m : ℕ} (v : Fin n → Fin m → ℝ) (X : Fin m → Option (Fin n)) (s : Fin n) :
    Prop :=
  ∀ i : Fin n, ¬ Envies v X i s

/-- One step of envy-cycle elimination (Algorithm 1) while the pool is nonempty: rotate the
bundles along a directed cycle of the envy graph, or, when the envy graph has no directed
cycle, give a good of the pool to a source. -/
def IsECEStep {n m : ℕ} (v : Fin n → Fin m → ℝ) (X Y : Fin m → Option (Fin n)) : Prop :=
  (∃ g : Fin m, X g = none) ∧
    ((∃ σ : Equiv.Perm (Fin n), IsEnvyCycleRotation v X σ ∧
        Y = fun g => Option.map (fun j => σ j) (X g)) ∨
      ((∀ σ : Equiv.Perm (Fin n), ¬ IsEnvyCycleRotation v X σ) ∧
        ∃ s : Fin n, ∃ g : Fin m, IsSource v X s ∧ X g = none ∧
          Y = Function.update X g (some s)))

/-- Approximate envy-freeness up to any `k` goods with factor `ρ` (Definition 2.1): for every
pair of agents `i, j` and every set `D` of `min k |A_j|` goods of `j`, possibly of value zero to
`i`, the value of `i` for her bundle is at least `ρ` times her value for the rest of `A_j`. -/
def IsApproxEFkX {n m : ℕ} (ρ : ℝ) (k : ℕ) (v : Fin n → Fin m → ℝ)
    (A : Fin m → Option (Fin n)) : Prop :=
  ∀ i j : Fin n, ∀ D ⊆ partBundle A j, D.card = min k (partBundle A j).card →
    ρ * goodsValue v i (partBundle A j \ D) ≤ goodsValue v i (partBundle A i)

/-- The guarantee of Theorem 3.4 for penalty `γ` and removal number `k`: the minimum of `1 / γ`
and `k (γ - 1) / (k - (k - 1) γ)`, with the second term omitted when `γ > (k + 1) / k`. For
`k = 1` and `γ` at most the golden ratio it equals `γ - 1`. -/
noncomputable def pnwGuarantee (γ : ℝ) (k : ℕ) : ℝ :=
  if ((k : ℝ) + 1) / k < γ then 1 / γ
  else min (1 / γ) ((k : ℝ) * (γ - 1) / ((k : ℝ) - ((k : ℝ) - 1) * γ))

/-- For every penalty `γ` in `(1, φ]`, every `k ≥ 1` and every factor `α` above the guarantee of
Theorem 3.4, some two-agent instance with nonnegative additive valuations has an execution of
Algorithm 2 with penalty `γ`, starting from a positive singleton allocation of maximum Nash
welfare, whose complete output is not `α`-EFkX. -/
def wishpool_target_prop : Prop :=
  ∀ γ : ℝ, 1 < γ → γ ≤ (1 + Real.sqrt 5) / 2 → ∀ k : ℕ, 1 ≤ k → ∀ α : ℝ, pnwGuarantee γ k < α →
    ∃ m : ℕ, ∃ v : Fin 2 → Fin m → ℝ, (∀ i g, 0 ≤ v i g) ∧
      ∃ X0 X A : Fin m → Option (Fin 2),
        IsMaxNashSingleton v X0 ∧ (∀ i : Fin 2, 0 < goodsValue v i (partBundle X0 i)) ∧
        Relation.ReflTransGen (IsImprovingStep γ v) X0 X ∧ IsLocalOptimum γ v X ∧
        Relation.ReflTransGen (IsECEStep v) X A ∧ (∀ g : Fin m, A g ≠ none) ∧
        ¬ IsApproxEFkX α k v A
