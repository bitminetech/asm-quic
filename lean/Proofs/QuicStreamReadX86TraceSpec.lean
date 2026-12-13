import Proofs.QuicStreamReadX86LoopStep
import Proofs.QuicStreamReadX86Return

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def headerEvents (k : Public) (link remaining len : Nat) : List Access :=
  [idle k.entry 29 3, idle k.entry 30 2] ++
  if link = 0 then [] else
  [idle k.entry 31 7, idle k.entry 32 2] ++
  if link % 8 ≠ 0 then [] else
  [idle k.entry 33 3, idle k.entry 34 3, idle k.entry 35 2] ++
  if k.values.arenaExtent < link + 16 then [] else
  [readAt k.entry 36 5 (address k.arena (link+8)), idle k.entry 37 3, idle k.entry 38 2] ++
  if len = 0 then [] else
  [idle k.entry 39 3, idle k.entry 40 2] ++
  if k.values.arenaExtent < link + 16 + len then [] else
  [idle k.entry 41 3, idle k.entry 42 2] ++
  if remaining < len then [] else
  [idle k.entry 43 5, readAt k.entry 44 4 (address k.arena link)]

def invalidEvents (k : Public) : List Access :=
  [idle k.entry 65 5, readAt k.entry 66 1 k.sp]

def okEvents (k : Public) : List Access :=
  [idle k.entry 69 2, readAt k.entry 70 1 k.sp]

def terminalEvents (k : Public) (remaining : Nat) : List Access :=
  [idle k.entry 63 3, idle k.entry 64 2] ++
    if remaining = 0 then okEvents k else invalidEvents k

def loopEvents (k : Public) (md : Nat → Chunk)
    (link remaining skip count written : Nat) : List Access :=
  let c := md link
  headerEvents k link remaining c.length ++
  if link = 0 then terminalEvents k remaining
  else if headerFits k.values.arenaExtent link then
    if h : chunkFits k.values.arenaExtent link remaining c then
      let copies := min count (c.length - skip)
      checkedEvents k skip c.length count link written ++
        loopEvents k md c.next (remaining - c.length) (skip - c.length) (count - copies) (written + copies)
    else invalidEvents k
  else invalidEvents k
termination_by remaining
decreasing_by
  change remaining - c.length < remaining
  have := h.1
  have := h.2.1
  omega

theorem headerEventsIrrelevant (k : Public) (link remaining len len' : Nat)
    (bad : ¬ headerFits k.values.arenaExtent link) :
    headerEvents k link remaining len = headerEvents k link remaining len' := by
  unfold headerFits chunkHeaderSize at bad
  unfold headerEvents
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

theorem headerEventsMatch {k : Public} {written : Nat} {s : State}
    (cur : Cursor k.entry k written s) :
    headerTrace k.entry s.cpu =
      headerEvents k s.cpu.regs.r11.toNat s.cpu.regs.rdi.toNat (chunkLength s.cpu).toNat := by
  have fit : s.cpu.regs.rcx < s.cpu.regs.r11 ↔ k.values.arenaExtent < s.cpu.regs.r11.toNat + 16 := by
    rw [cur.extent, BitVec.lt_def]
    omega
  have addr := chunkAddressEq cur
  have lenAddr : chunkAddress s.cpu + 8 = address k.arena (s.cpu.regs.r11.toNat + 8) := by
    rw [← address_add, addr]
    rfl
  have link : s.cpu.regs.r11 = 0#64 ↔ s.cpu.regs.r11.toNat = 0 := BitVec.toNat_inj.symm
  have aligned : s.cpu.regs.r11 &&& 7 ≠ 0#64 ↔ s.cpu.regs.r11.toNat % 8 ≠ 0 :=
    not_congr (maskCheck _)
  have empty : chunkLength s.cpu = 0#64 ↔ (chunkLength s.cpu).toNat = 0 := BitVec.toNat_inj.symm
  unfold headerTrace headerEvents
  simp only [link, aligned, fit]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  rename_i within
  have bound : s.cpu.regs.r11 ≤ s.cpu.regs.rcx := by
    change s.cpu.regs.r11.toNat ≤ s.cpu.regs.rcx.toNat
    rw [cur.extent] at within
    omega
  have limit : s.cpu.regs.rcx - s.cpu.regs.r11 < chunkLength s.cpu ↔
      k.values.arenaExtent < s.cpu.regs.r11.toNat + 16 + (chunkLength s.cpu).toNat := by
    rw [cur.extent, BitVec.lt_def, BitVec.toNat_sub_of_le bound]
    change s.cpu.regs.r11.toNat ≤ s.cpu.regs.rcx.toNat at bound
    omega
  rw [lenAddr]
  simp only [empty, limit, addr, BitVec.lt_def]

theorem loopEventsPublic (k : Public) (md md' : Nat → Chunk)
    (agreement : ∀ link remaining, Reaches k md link remaining →
      headerFits k.values.arenaExtent link → md link = md' link) :
    ∀ remaining link skip count written, Reaches k md link remaining →
      loopEvents k md link remaining skip count written =
      loopEvents k md' link remaining skip count written := by
  intro remaining
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro link skip count written reaches
    rw [loopEvents, loopEvents]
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

end Quic.StreamRead.X86_64
