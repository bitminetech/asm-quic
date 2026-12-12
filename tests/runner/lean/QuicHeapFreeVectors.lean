import Reference.QuicHeapFree

open Quic.HeapAlloc Quic.HeapFree

private def fixtureStart : Nat := 1480
private def fixtureExtent : Nat := 1992

private def fixtureBlocks : List Block :=
  [⟨0, 6, false⟩, ⟨64, 6, true⟩, ⟨128, 7, true⟩, ⟨256, 6, false⟩, ⟨320, 6, true⟩, ⟨384, 6, true⟩, ⟨448, 6, false⟩]

private def fixtureLists (order : Nat) : List Nat :=
  if order = 6 then [320, 64, 384] else if order = 7 then [128] else []

private def fixtureMetadata : List Write :=
  [⟨0, 8, fixtureExtent⟩, ⟨944, 8, fixtureStart⟩, ⟨952, 8, 512⟩, ⟨960, 8, 192⟩] ++
  (List.range 64).map (fun k => ⟨headField k, 8, link (fixtureLists k).head?⟩) ++
  fixtureBlocks.flatMap (fun b => [⟨fixtureStart + b.offset, 4, b.order⟩,
    ⟨fixtureStart + b.offset + 4, 4, if b.free then 1 else 0⟩]) ++
  [⟨1808, 8, 64⟩, ⟨1816, 8, noBlock⟩, ⟨1552, 8, 384⟩, ⟨1560, 8, 320⟩,
   ⟨1872, 8, noBlock⟩, ⟨1880, 8, 64⟩, ⟨1616, 8, noBlock⟩, ⟨1624, 8, noBlock⟩]

private def seedBytes : Bytes := fun address => UInt8.ofNat ((address * 73 + 19) % 256)

private def fixtureBytes : Bytes :=
  fixtureMetadata.foldl (fun mem w => w.apply mem) seedBytes

private theorem fixture_complete (offset : Nat) (fit : offset < 512) :
    ∃ b, b ∈ fixtureBlocks ∧ b.covers offset ∧
      ∀ other ∈ fixtureBlocks, other.covers offset → other = b := by
  by_cases h0 : offset < 64
  · refine ⟨⟨0, 6, false⟩, by decide, ?_, ?_⟩
    · unfold Block.covers blockBytes; simp; omega
    · intro other member covered
      simp only [fixtureBlocks, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (simp [Block.covers, blockBytes] at covered; omega)
  by_cases h1 : offset < 128
  · refine ⟨⟨64, 6, true⟩, by decide, ?_, ?_⟩
    · unfold Block.covers blockBytes; simp; omega
    · intro other member covered
      simp only [fixtureBlocks, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (simp [Block.covers, blockBytes] at covered; omega)
  by_cases h2 : offset < 256
  · refine ⟨⟨128, 7, true⟩, by decide, ?_, ?_⟩
    · unfold Block.covers blockBytes; simp; omega
    · intro other member covered
      simp only [fixtureBlocks, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (simp [Block.covers, blockBytes] at covered; omega)
  by_cases h3 : offset < 320
  · refine ⟨⟨256, 6, false⟩, by decide, ?_, ?_⟩
    · unfold Block.covers blockBytes; simp; omega
    · intro other member covered
      simp only [fixtureBlocks, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (simp [Block.covers, blockBytes] at covered; omega)
  by_cases h4 : offset < 384
  · refine ⟨⟨320, 6, true⟩, by decide, ?_, ?_⟩
    · unfold Block.covers blockBytes; simp; omega
    · intro other member covered
      simp only [fixtureBlocks, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (simp [Block.covers, blockBytes] at covered; omega)
  by_cases h5 : offset < 448
  · refine ⟨⟨384, 6, true⟩, by decide, ?_, ?_⟩
    · unfold Block.covers blockBytes; simp; omega
    · intro other member covered
      simp only [fixtureBlocks, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (simp [Block.covers, blockBytes] at covered; omega)
  refine ⟨⟨448, 6, false⟩, by decide, ?_, ?_⟩
  · unfold Block.covers blockBytes; simp; omega
  · intro other member covered
    simp only [fixtureBlocks, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (simp [Block.covers, blockBytes] at covered; omega)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 5000000 in
private def fixture : Heap fixtureBytes fixtureExtent where
  start := fixtureStart
  top := 9
  blocks := fixtureBlocks
  freeList := fixtureLists
  sizeWord := by decide
  startWord := by decide
  size := by decide
  minimum := by decide
  maximum := by decide
  startAligned := by decide
  containsHeap := by decide
  uniqueBlock := by decide
  complete := fixture_complete
  headers := by
    intro b member
    simp only [fixtureBlocks, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  used := by decide
  listed := by
    intro order
    by_cases six : order = 6
    · subst order
      decide
    · by_cases seven : order = 7
      · subst order
        decide
      · refine ⟨by simp [fixtureLists, six, seven], ?_, by simp [fixtureLists, six, seven]⟩
        intro b member free ord
        simp only [fixtureBlocks, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  heads := by
    intro order bound
    have all : ∀ k : Fin 64, readLE fixtureBytes (headField k.val) 8 =
      link (fixtureLists k.val).head? := by decide +kernel
    exact all ⟨order, bound⟩
  links := by
    intro order i off hit
    by_cases six : order = 6
    · subst order
      match i with
      | 0 | 1 | 2 =>
        simp [fixtureLists] at hit
        subst off
        decide
      | n + 3 => simp [fixtureLists] at hit
    · by_cases seven : order = 7
      · subst order
        cases i with
        | zero =>
          simp [fixtureLists] at hit
          subst off
          decide
        | succ i => simp [fixtureLists] at hit
      · simp [fixtureLists, six, seven] at hit

private def expected (replacements : List Write) : Bytes :=
  replacements.foldl (fun mem w => w.apply mem) fixtureBytes

def main : IO Unit := do
  let vectors : List (Nat × List Write) :=
    [(0, []),
     (1496, [⟨960, 8, 128⟩, ⟨1808, 8, 384⟩, ⟨1880, 8, 320⟩,
       ⟨1548, 4, 0⟩, ⟨1024, 8, noBlock⟩, ⟨1612, 4, 0⟩,
       ⟨1480, 4, 8⟩, ⟨1484, 4, 1⟩, ⟨1488, 8, noBlock⟩, ⟨1496, 8, noBlock⟩, ⟨1032, 8, 0⟩]),
     (1752, [⟨960, 8, 128⟩, ⟨1016, 8, 64⟩, ⟨1560, 8, noBlock⟩,
       ⟨1804, 4, 0⟩, ⟨1736, 4, 7⟩, ⟨1740, 4, 1⟩, ⟨1744, 8, 128⟩,
       ⟨1752, 8, noBlock⟩, ⟨1624, 8, 256⟩, ⟨1024, 8, 256⟩]),
     (1944, [⟨960, 8, 128⟩, ⟨1552, 8, noBlock⟩, ⟨1868, 4, 0⟩,
       ⟨1864, 4, 7⟩, ⟨1868, 4, 1⟩, ⟨1872, 8, 128⟩, ⟨1880, 8, noBlock⟩,
       ⟨1624, 8, 384⟩, ⟨1024, 8, 384⟩])]
  for (payload, expectedWrites) in vectors do
    unless writes fixture payload == expectedWrites do
      throw (IO.userError s!"reference write sequence mismatch at {payload}")
    for address in [0:fixtureExtent+32] do
      unless after fixture payload address == expected expectedWrites address do
        throw (IO.userError s!"reference byte mismatch at {payload}:{address}")
  IO.println s!"PASS {vectors.length} heap-free reference vectors, {fixtureExtent+32} bytes each"
