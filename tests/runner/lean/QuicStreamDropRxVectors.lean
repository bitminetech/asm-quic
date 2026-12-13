import Reference.QuicStreamDropRx

open Quic.HeapAlloc
open Quic.StreamDropRx (Releases detach)

private def start : Nat := 1832
private def extent : Nat := 1960
private def stream : Nat := 1480
private def head : Nat := 1784

private def blocks (released : Bool) : List Block :=
  [⟨0, 6, false⟩, ⟨64, 6, released⟩]

private def freeList (released : Bool) (k : Nat) : List Nat :=
  if released && k == 6 then [64] else []

private def fixtureWrites (chain : List Nat) : List Write :=
  [⟨0, 8, extent⟩, ⟨928, 8, stream⟩, ⟨936, 8, 1⟩, ⟨944, 8, start⟩,
   ⟨952, 8, 128⟩, ⟨960, 8, 128⟩, ⟨1484, 4, 1⟩,
   ⟨head, 8, chain.headD 0⟩, ⟨start, 4, 6⟩, ⟨start + 4, 4, 0⟩,
   ⟨start + 64, 4, 6⟩, ⟨start + 68, 4, 0⟩,
   ⟨start + 16, 8, 0⟩, ⟨start + 80, 8, (chain[1]?).getD 0⟩] ++
    (List.range 64).map (fun k => ⟨headField k, 8, noBlock⟩)

private def applyWrites (ws : List Write) (m : Bytes) :=
  ws.foldl (fun b w => w.apply b) m

private def fixture (chain : List Nat) : Bytes :=
  applyWrites (fixtureWrites chain) (fun i => UInt8.ofNat (17 * i + 113))

private def firstWrites : List Write :=
  [⟨960, 8, 64⟩, ⟨1896, 4, 6⟩, ⟨1900, 4, 1⟩, ⟨1904, 8, noBlock⟩,
   ⟨1912, 8, noBlock⟩, ⟨1016, 8, 64⟩]

private def secondWrites : List Write :=
  [⟨960, 8, 0⟩, ⟨1016, 8, noBlock⟩, ⟨1900, 4, 0⟩,
   ⟨1832, 4, 7⟩, ⟨1836, 4, 1⟩, ⟨1840, 8, noBlock⟩, ⟨1848, 8, noBlock⟩,
   ⟨1024, 8, 0⟩]

private def singleton : List Nat := [1912]
private def pair : List Nat := [1912, 1848]

private inductive Stage
  | singleton
  | pairFirst
  | pairSecond

private def Stage.released : Stage → Bool
  | .pairSecond => true
  | _ => false

private def firstPairBytes : Bytes := (detach stream [1848]).apply (fixture pair)

private def beforeRelease : Stage → Bytes
  | .singleton => (detach stream []).apply (fixture singleton)
  | .pairFirst => firstPairBytes
  | .pairSecond => (detach stream []).apply (applyWrites firstWrites firstPairBytes)

private theorem complete (released : Bool) (off : Nat) (fit : off < 128) :
    ∃ b, b ∈ blocks released ∧ b.covers off ∧
      ∀ other ∈ blocks released, other.covers off → other = b := by
  by_cases low : off < 64
  · refine ⟨⟨0, 6, false⟩, by simp [blocks], ?_, ?_⟩
    · simpa [Block.covers, blockBytes] using low
    · intro b hb cov
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · rfl
      · simp [Block.covers, blockBytes] at cov
        omega
  · refine ⟨⟨64, 6, released⟩, by simp [blocks], ?_, ?_⟩
    · simp [Block.covers, blockBytes]
      omega
    · intro b hb cov
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · simp [Block.covers, blockBytes] at cov
        omega
      · rfl

set_option maxRecDepth 6500 in
set_option maxHeartbeats 3000000 in
private def fixtureHeap (stage : Stage) : Heap (beforeRelease stage) extent where
  start := start
  top := 7
  blocks := blocks stage.released
  freeList := freeList stage.released
  sizeWord := by cases stage <;> decide
  startWord := by cases stage <;> decide
  size := by cases stage <;> decide
  minimum := by decide
  maximum := by decide
  startAligned := by decide
  containsHeap := by decide
  uniqueBlock := by cases stage <;> decide
  complete := complete stage.released
  headers := by
    intro b hb
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> cases stage <;> decide
  used := by cases stage <;> decide
  listed := by
    intro order
    by_cases eq : order = 6
    · subst order
      cases stage <;> decide
    · refine ⟨by simp [freeList, eq], ?_, by simp [freeList, eq]⟩
      intro b hb _ bo
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> exact False.elim (eq bo.symm)
  heads := by
    intro order bound
    cases stage
    · have all : ∀ k : Fin 64, readLE (beforeRelease .singleton) (headField k.val) 8 =
          link (freeList false k.val).head? := by decide +kernel
      exact all ⟨order, bound⟩
    · have all : ∀ k : Fin 64, readLE (beforeRelease .pairFirst) (headField k.val) 8 =
          link (freeList false k.val).head? := by decide +kernel
      exact all ⟨order, bound⟩
    · have all : ∀ k : Fin 64, readLE (beforeRelease .pairSecond) (headField k.val) 8 =
          link (freeList true k.val).head? := by decide +kernel
      exact all ⟨order, bound⟩
  links := by
    intro order index off hit
    cases stage
    · simp [Stage.released, freeList] at hit
    · simp [Stage.released, freeList] at hit
    · by_cases eq : order = 6
      · subst order
        cases index
        · simp [Stage.released, freeList] at hit
          subst off
          decide
        · simp [Stage.released, freeList] at hit
      · simp [Stage.released, freeList, eq] at hit

private def specWrites : List Nat → List Write
  | [1912] => (detach stream []) :: Quic.HeapFree.writes (fixtureHeap .singleton) 1912
  | [1912, 1848] => (detach stream [1848]) ::
      (Quic.HeapFree.writes (fixtureHeap .pairFirst) 1912 ++
        (detach stream []) :: Quic.HeapFree.writes (fixtureHeap .pairSecond) 1848)
  | _ => []

private def specFinal : List Nat → Bytes
  | [1912] => Quic.HeapFree.after (fixtureHeap .singleton) 1912
  | [1912, 1848] => Quic.HeapFree.after (fixtureHeap .pairSecond) 1848
  | _ => fixture []

set_option maxRecDepth 6500 in
private theorem emptySpec :
    Releases extent stream (fixture []) [] (specWrites []) (specFinal []) :=
  .empty (fixture [])

set_option maxRecDepth 6500 in
private theorem singletonSpec :
    Releases extent stream (fixture singleton) singleton (specWrites singleton) (specFinal singleton) := by
  exact .cons (fixtureHeap .singleton) ⟨⟨64, 6, false⟩, by decide⟩ (.empty _)

set_option maxRecDepth 6500 in
private theorem pairSpec :
    Releases extent stream (fixture pair) pair (specWrites pair) (specFinal pair) := by
  refine .cons (fixtureHeap .pairFirst) ⟨⟨64, 6, false⟩, by decide⟩ ?_
  simp only [Quic.HeapFree.after]
  exact .cons (fixtureHeap .pairSecond) ⟨⟨0, 6, false⟩, by decide⟩ (.empty _)

def main : IO Unit := do
  let cases : List (List Nat × List Write) :=
    [([], []), (singleton, ⟨head, 8, 0⟩ :: firstWrites),
     (pair, [⟨head, 8, 1848⟩] ++ firstWrites ++ [⟨head, 8, 0⟩] ++ secondWrites)]
  for (chain, expected) in cases do
    let initial := fixture chain
    let computed := specWrites chain
    unless computed == expected do
      throw (IO.userError s!"release writes mismatch for {chain}")
    for i in [:extent + 32] do
      unless specFinal chain i == applyWrites expected initial i do
        throw (IO.userError s!"release state mismatch for {chain} at {i}")
  IO.println s!"PASS {cases.length} receive release reference vectors, {extent + 32} bytes each"
