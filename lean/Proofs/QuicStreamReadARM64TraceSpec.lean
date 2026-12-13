import Proofs.QuicStreamReadARM64Events

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 4096

def headerEventsOf (k : Public) (link remaining len : Nat) : List Access :=
  [idle k.entry 28] ++
  if link = 0 then [] else
  [idle k.entry 29, idle k.entry 30] ++
  if link % 8 ≠ 0 then [] else
  [idle k.entry 31, idle k.entry 32] ++
  if link + 16 > k.values.arenaExtent then [] else
  [idle k.entry 33, readAt k.entry 34 (address k.arena (link+8)), idle k.entry 35] ++
  if len = 0 then [] else
  [idle k.entry 36, idle k.entry 37] ++
  if link + 16 + len > k.values.arenaExtent then [] else
  [idle k.entry 38, idle k.entry 39] ++
  if len > remaining then [] else
  [readAt k.entry 40 (address k.arena link)]

def selectionEventsOf (base : Address) (skip len count : Nat) : List Access :=
  [idle base 41, idle base 42] ++
  if len ≤ skip then [idle base 57, idle base 58]
  else [idle base 43] ++
    if count = 0 then [] else [idle base 44, idle base 45, idle base 46]

def copyEventsOf (k : Public) (link len skip count written : Nat) : List Access :=
  if len ≤ skip ∨ count = 0 then []
  else copyTrace k.entry (address k.arena (link+16+skip))
    (address (destination k).base written) count (min count (len-skip)) ++
    [idle k.entry 55, idle k.entry 56]

def terminalEventsOf (base : Address) (remaining : Nat) : List Access :=
  let exit := if remaining = 0 then 64 else 60
  [idle base 59, idle base exit, idle base (exit+1)]

def loopEventsOf (k : Public) (md : Nat → Chunk)
    (link remaining skip count written : Nat) : List Access :=
  let c := md link
  headerEventsOf k link remaining c.length ++
  if link = 0 then terminalEventsOf k.entry remaining
  else if headerFits k.values.arenaExtent link then
    if h : chunkFits k.values.arenaExtent link remaining c then
      let copies := min count (c.length - skip)
      selectionEventsOf k.entry skip c.length count ++
      copyEventsOf k link c.length skip count written ++
      loopEventsOf k md c.next (remaining - c.length) (skip - c.length) (count - copies) (written + copies)
    else [idle k.entry 60, idle k.entry 61]
  else [idle k.entry 60, idle k.entry 61]
termination_by remaining
decreasing_by
  change remaining - c.length < remaining
  have := h.1
  have := h.2.1
  omega

theorem headerEventsIrrelevant (k : Public) (link remaining len len' : Nat)
    (bad : ¬ headerFits k.values.arenaExtent link) :
    headerEventsOf k link remaining len = headerEventsOf k link remaining len' := by
  unfold headerFits chunkHeaderSize at bad
  unfold headerEventsOf
  split
  · rfl
  rename_i nonnull
  split
  · rfl
  rename_i aligned
  have beyond : k.values.arenaExtent < link + 16 := by
    have zero := Classical.not_not.mp aligned
    omega
  rw [if_pos beyond, if_pos beyond]

theorem loopEventsPublic (k : Public) (md md' : Nat → Chunk)
    (agreement : ∀ link remaining, Reaches k md link remaining →
      headerFits k.values.arenaExtent link → md link = md' link) :
    ∀ remaining link skip count written, Reaches k md link remaining →
      loopEventsOf k md link remaining skip count written =
      loopEventsOf k md' link remaining skip count written := by
  intro remaining
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro link skip count written reaches
    rw [loopEventsOf, loopEventsOf]
    by_cases none : link = 0
    · rw [if_pos none, if_pos none]
      have notHeader : ¬ headerFits k.values.arenaExtent link := fun h => by
        have := h.1
        omega
      rw [headerEventsIrrelevant k link remaining (md link).length (md' link).length notHeader]
    rw [if_neg none, if_neg none]
    by_cases header : headerFits k.values.arenaExtent link
    · rw [if_pos header, if_pos header, ← agreement _ _ reaches header]
      by_cases chunk : chunkFits k.values.arenaExtent link remaining (md link)
      · rw [dif_pos chunk, dif_pos chunk]
        have decrease : remaining - (md link).length < remaining := by
          have := chunk.1
          have := chunk.2.1
          omega
        dsimp only
        rw [ih _ decrease _ _ _ _ (.next reaches header chunk)]
      · rw [dif_neg chunk, dif_neg chunk]
    · rw [if_neg header, if_neg header,
        headerEventsIrrelevant k link remaining (md link).length (md' link).length header]

end Quic.StreamRead.ARM64
