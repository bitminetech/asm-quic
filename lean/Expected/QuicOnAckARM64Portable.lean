import Models.QuicOnAckARM64Portable
import Expected.QuicOnAckARM64History

namespace Quic.OnAck.ARM64.Portable

/-- The explicit-entry prologue shifts by one word, and local action bytes
from that point keep their legacy encoding. Direct calls are re-linked. -/
def legacyCallSites : List Nat :=
  [0x54, 0x138, 0x1cc, 0x220, 0x238, 0x260, 0x2a0, 0x2b4, 0x2d8, 0x2fc]

def InteriorExpected : Prop :=
  ∀ i : Fin 201, 12 ≤ i.val → 4 * i.val ∉ legacyCallSites →
    word (4 * i.val + 4) = armWord (4 * i.val)

open Arm64

/-- After the common stack save, initialize all ACK recovery inputs from
the explicit pointers. The saved-register values are unconstrained. -/
def EntryArgumentsExpected : Prop :=
  ∀ (base : Word) (s : State),
    s.status = .Running → s.pc = addr base 0x20 →
    (∀ j : Fin 5, code base s.mem (0x20 + 4 * j.val)) →
    (∀ j : Fin 4, s.mem.canRead (reg s 1#5 + BitVec.ofNat 64 (8 * j.val)) 8 = true) →
    ∃ t events, Fetched (program base) s events t ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.pc = addr base 0x34 ∧
      reg t 27#5 = reg s 0#5 ∧
      reg t 19#5 = reg s 0#5 + s.mem.read64 (reg s 1#5) ∧
      reg t 20#5 = s.mem.read64 (reg s 1#5 + 8#64) ∧
      reg t 21#5 = reg s 2#5 ∧
      reg t 22#5 = s.mem.read64 (reg s 1#5 + 16#64) ∧
      reg t 23#5 = s.mem.read64 (reg s 1#5 + 24#64) ∧
      events.length = 5

def loadedBody (base : Word) (m : Memory) : Prop :=
  ∀ i : Fin 202, code base m (4 * i.val)

def RecordExpected : Prop :=
  ∀ (base : Word) (s : State),
    s.status = .Running → s.pc = addr base 0x14c → loadedBody base s.mem →
    s.mem.canRead (reg s 0#5 + 16#64) 8 = true →
    (recordSpace (recordInfo s) = reg s 20#5 → s.mem.canRead (reg s 0#5) 8 = true) →
    (∀ index < (reg s 22#5).toNat,
      s.mem.canRead (rangeAddress (reg s 21#5) index) 8 = true ∧
      s.mem.canRead (rangeAddress (reg s 21#5) index + 8#64) 8 = true) →
    ∃ t events, Fetched (program base) s events t ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.pc = addr base (if recordMatches s then 0x190 else 0x11c) ∧
      reg t 9#5 = recordInfo s ∧
      (∀ r, r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        reg t r = reg s r) ∧
      (recordMatches s = true → reg t 10#5 = s.mem.read64 (reg s 0#5)) ∧
      events.length ≤ 9 * (reg s 22#5).toNat + 10

def RTTExpected : Prop :=
  ∀ (base : Word) (s : State),
    s.status = .Running → s.pc = addr base 0x1dc → loadedBody base s.mem →
    (rttFlags s → s.mem.canRead (reg s 27#5 + 0xd0#64) 8 = true ∧
      s.spAligned = true ∧ s.mem.canRead s.sp 8 = true) →
    ∃ t events, Fetched (program base) s events t ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.pc = addr base (if rttEligible s then 0x200 else 0x228) ∧
      (∀ r, r ≠ 9#5 → r ≠ 10#5 → reg t r = reg s r) ∧
      (rttEligible s → reg t 9#5 = rttNow s - rttSent s) ∧ events.length ≤ 9

def EmptyExpected : Prop :=
  ∀ (base : Word) (s : State) (firstHandshake : Bool),
    s.status = .Running → s.pc = addr base 0x1d8 → loadedBody base s.mem →
    reg s 25#5 = (if firstHandshake then 8#64 else 0#64) →
    ∃ t events, Fetched (program base) s events t ∧
      t.status = .Running ∧ t.pc = addr base (if firstHandshake then 0x2f8 else 0x304) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ (∀ r, r ≠ 9#5 → reg t r = reg s r) ∧
      events.length = (if firstHandshake then 5 else 1)

inductive HistoryMemory (base space ranges count : Word) : Nat → Word → Memory → Prop where
  | exhausted {row m} : loadedBody base m → HistoryMemory base space ranges count 0 row m
  | row {fuel row m} :
      loadedBody base m →
      m.canRead (row + 16) 8 = true →
      (m.read64 (row + 16) &&& 3 = space → m.canRead row 8 = true) →
      (∀ index < count.toNat, m.canRead (rangeAddress ranges index) 8 = true ∧
        m.canRead (rangeAddress ranges index + 8#64) 8 = true) →
      (m.read64 (row + 16) &&& 3 = space →
        (firstRange m ranges (m.read64 row) 0 count.toNat).isSome = true →
        m.canWrite (row + 16) 8 = true ∧
        ∀ j : Fin 3, ∀ k < 4, ∀ l < 8,
          addr base (0x10c + 4 * j.val) + BitVec.ofNat 64 k ≠ row + 16 + BitVec.ofNat 64 l) →
      HistoryMemory base space ranges count fuel (row + 24) (markRow m row space ranges count) →
      HistoryMemory base space ranges count (fuel + 1) row m

def HistoryExpected : Prop :=
  ∀ (base : Word) (s : State) (fuel : Nat),
    s.status = .Running → s.pc = addr base 0xc4 → (reg s 10#5).toNat = fuel →
    HistoryMemory base (reg s 20#5) (reg s 21#5) (reg s 22#5) fuel (reg s 9#5) s.mem →
    ∃ t events, Fetched (program base) s events t ∧
      t.pc = addr base 0x118 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = markHistory (reg s 20#5) (reg s 21#5) (reg s 22#5) fuel (reg s 9#5) s.mem ∧
      reg t 10#5 = 0#64 ∧ reg t 20#5 = reg s 20#5 ∧
      reg t 21#5 = reg s 21#5 ∧ reg t 22#5 = reg s 22#5 ∧
      events.length ≤ (9 * (reg s 22#5).toNat + 14) * fuel + 1

end Quic.OnAck.ARM64.Portable
