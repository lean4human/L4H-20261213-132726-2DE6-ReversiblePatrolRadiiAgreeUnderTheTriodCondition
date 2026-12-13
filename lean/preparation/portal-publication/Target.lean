import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory

def KowalGraphMove {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v

/-- A robber observes the full physical cop history and remembers its own vertices.
Both lists are newest first. Their lengths also give the turn number. -/
abbrev KowalObservedStrategy (V : Type*) := List V → List V → V

def kowalRobberStep {V : Type*} (σ : KowalObservedStrategy V) (c' : V)
    (h : List V × List V) : List V × List V :=
  (c' :: h.1, σ h.1 h.2 :: h.2)

def kowalHistory {V : Type*} (σ : KowalObservedStrategy V) (c : ℕ → V)
    (h : List V × List V) : ℕ → List V × List V
  | 0 => h
  | t + 1 => kowalRobberStep σ (c (t + 1)) (kowalHistory σ c h t)

def kowalRobberAt {V : Type*} (σ : KowalObservedStrategy V) (c : ℕ → V)
    (h : List V × List V) (t : ℕ) : V :=
  (kowalHistory σ c h t).2.headD (c 0)

/-- A move in the fixed walk may stay or change the index by one. Index zero
allows a stay or a forward move. -/
def KowalIndexStep (length i j : ℕ) : Prop :=
  i ≤ length ∧ j ≤ length ∧ (j = i ∨ j = i + 1 ∨ i = j + 1)

/-- A strategy can be extended by any legal moves on histories off its actual plays. -/
def KowalLegalStrategyFor {V : Type*} (G : SimpleGraph V) (σ : KowalObservedStrategy V) : Prop :=
  ∀ (cs rs : List V) (r : V), KowalGraphMove G r (σ cs (r :: rs))

/-- The patrol is announced before play and the cop starts at index zero. Each
trace step stays at its current index or traverses one edge of this fixed walk. -/
def KowalFollowsPatrol (length : ℕ) (indices : ℕ → ℕ) : Prop :=
  indices 0 = 0 ∧ ∀ t, KowalIndexStep length (indices t) (indices (t + 1))

/-- On a connected graph, capture occurs on placement or after either player's
individual move if the graph distance is at most the given radius. The robber
moves before the cop in each round. -/
def KowalCapturesWithin {V : Type*} (G : SimpleGraph V) (radius : ℕ)
    (σ : KowalObservedStrategy V) (c : ℕ → V) (r : V) (n : ℕ) : Prop :=
  G.dist (c 0) r ≤ radius ∨
    ∃ t < n, let v := kowalRobberAt σ c ([c 0], [r]) (t + 1)
      G.dist (c t) v ≤ radius ∨ G.dist (c (t + 1)) v ≤ radius

/-- On a connected graph, a sure strategy has a winning trace independent of
the robber. With no robber observations, any realization of an unconditional
winning cop policy would itself be such a trace. -/
def KowalSureAt {V : Type*} (G : SimpleGraph V) (radius : ℕ) : Prop :=
  ∃ (length : ℕ) (walk : ℕ → V) (indices : ℕ → ℕ),
    (∀ i < length, G.Adj (walk i) (walk (i + 1))) ∧ KowalFollowsPatrol length indices ∧
    ∀ σ, KowalLegalStrategyFor G σ → ∀ r,
      ∃ n, KowalCapturesWithin G radius σ (walk ∘ indices) r n

/-- On a connected graph, one announced walk and a probability law on blind cop
play give almost-sure capture for each legal observable robber policy and
initial vertex. -/
def KowalAlmostSureAt {V : Type*} (G : SimpleGraph V) (radius : ℕ) : Prop :=
  ∃ (length : ℕ) (walk : ℕ → V),
    (∀ i < length, G.Adj (walk i) (walk (i + 1))) ∧
    ∃ (Ω : Type) (m : MeasurableSpace Ω), by
      letI := m
      exact ∃ (μ : Measure Ω) (indices : Ω → ℕ → ℕ),
        IsProbabilityMeasure μ ∧ Measurable indices ∧
        (∀ ω, KowalFollowsPatrol length (indices ω)) ∧
        ∀ σ, KowalLegalStrategyFor G σ → ∀ r,
          ∀ᵐ ω ∂μ, ∃ n, KowalCapturesWithin G radius σ (walk ∘ indices ω) r n

def kowalInducedDegree {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (v : V) : ℕ :=
  (s.filter (G.Adj v)).card

/-- Kowal's induced triods, with their unique degree-three origin. -/
def KowalGraphTriod {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (o : (s : Set V)) : Prop :=
  (G.induce (s : Set V)).IsTree ∧ (G.induce (s : Set V)).degree o = 3 ∧
  (∀ v : (s : Set V), (G.induce (s : Set V)).degree v = 3 → v = o) ∧
  (s.filter (fun v => kowalInducedDegree G s v = 1)).card = 3

/-- In an induced triod (`KowalGraphTriod G s o`), the closest leaf is at distance
`k` from the origin. -/
def KowalGraphTriodSize {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (o : (s : Set V)) (k : ℕ) : Prop :=
  (∀ v : (s : Set V), (G.induce (s : Set V)).degree v = 1 →
    k ≤ (G.induce (s : Set V)).dist o v) ∧
  ∃ v : (s : Set V), (G.induce (s : Set V)).degree v = 1 ∧
    (G.induce (s : Set V)).dist o v = k

/-- The greatest distance in the connected ambient graph to the nearest vertex
of the triod `s`. -/
def KowalGraphTriodEccentricity {V : Type*} (G : SimpleGraph V) (s : Finset V) (k : ℕ) : Prop :=
  (∀ u : V, ∃ v ∈ s, G.dist u v ≤ k) ∧
  ∃ u : V, ∀ v ∈ s, k ≤ G.dist u v

/-- Maximize the size over all induced triods, then minimize eccentricity
over the induced triods of that maximum size. -/
def KowalHasTriodParameters {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (size ecc : ℕ) : Prop :=
  (∃ s o, KowalGraphTriod G s o ∧ KowalGraphTriodSize G s o size ∧ KowalGraphTriodEccentricity G s ecc) ∧
  (∀ s o k, KowalGraphTriod G s o → KowalGraphTriodSize G s o k → k ≤ size) ∧
  (∀ s o k, KowalGraphTriod G s o → KowalGraphTriodSize G s o size → KowalGraphTriodEccentricity G s k →
    ecc ≤ k)

/-- On a connected graph, both parameters are zero in the absence of a triod. -/
def KowalGraphTriodParameters {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (size ecc : ℕ) : Prop :=
  (size = 0 ∧ ecc = 0 ∧ ¬ ∃ s o, KowalGraphTriod G s o) ∨ KowalHasTriodParameters G size ecc

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (size ecc sure almostSure : ℕ),
    G.IsTree → KowalGraphTriodParameters G size ecc → ecc / 2 = size / 2 →
    IsLeast {k | KowalSureAt G k} sure → IsLeast {k | KowalAlmostSureAt G k} almostSure →
    almostSure = sure
