import Models.QuicOnAckARM64

namespace Quic.OnAck.ARM64

open Arm64

def historyInfo (s : State) : Word := reg s 9#5 + 16

def historyCodeApart (base : Word) (s : State) : Prop :=
  ∀ j : Fin 3, ∀ k < 4, ∀ l < 8,
    addr base (0x108 + 4 * j.val) + BitVec.ofNat 64 k ≠
      historyInfo s + BitVec.ofNat 64 l

/-- Marked and unmarked rows both advance exactly one history slot. The marked
path modifies the packed info word while keeping its other bits. -/
def HistorySuffixExpected : Prop :=
  ∀ (base : Word) (s : State) (marked : Bool),
    s.status = .Running →
    s.pc = addr base (if marked then 0x100 else 0x108) →
    (∀ j : Fin 5, code base s.mem (0x100 + 4 * j.val)) →
    (marked = true → s.mem.canWrite (historyInfo s) 8 = true ∧ historyCodeApart base s) →
    ∃ t events, Fetched (program base) s events t ∧
      t.pc = addr base 0xc0 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = (if marked then s.mem.write64 (historyInfo s) (reg s 11#5 ||| 4) else s.mem) ∧
      reg t 9#5 = reg s 9#5 + 24 ∧ reg t 10#5 = reg s 10#5 - 1 ∧
      (∀ r, r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → reg t r = reg s r) ∧
      events.length = (if marked then 5 else 3)

def historyRowSpace (s : State) : Word := s.mem.read64 (historyInfo s) &&& 3

/-- The loop header checks exhaustion and the packet-number space before
entering the range scan with the packet-number cursor reset. -/
def HistoryPrefixExpected : Prop :=
  ∀ (base : Word) (s : State),
    s.status = .Running → s.pc = addr base 0xc0 →
    (∀ j : Fin 7, code base s.mem (0xc0 + 4 * j.val)) →
    (reg s 10#5 ≠ 0#64 → s.mem.canRead (historyInfo s) 8 = true) →
    (reg s 10#5 ≠ 0#64 → historyRowSpace s = reg s 20#5 → s.mem.canRead (reg s 9#5) 8 = true) →
    ∃ t events, Fetched (program base) s events t ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.pc = addr base
        (if reg s 10#5 = 0#64 then 0x114 else if historyRowSpace s = reg s 20#5 then 0xdc else 0x108) ∧
      (∀ r, r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → reg t r = reg s r) ∧
      (reg s 10#5 ≠ 0#64 → reg t 11#5 = s.mem.read64 (historyInfo s)) ∧
      (reg s 10#5 ≠ 0#64 → historyRowSpace s = reg s 20#5 →
        reg t 12#5 = s.mem.read64 (reg s 9#5) ∧ reg t 13#5 = 0#64) ∧
      events.length = (if reg s 10#5 = 0#64 then 1 else if historyRowSpace s = reg s 20#5 then 7 else 5)

def historyMatch (s : State) : Bool :=
  decide (historyRowSpace s = reg s 20#5) &&
    (firstRange s.mem (reg s 21#5) (s.mem.read64 (reg s 9#5)) 0 (reg s 22#5).toNat).isSome

/-- One nonempty history iteration reads an inclusive range match and writes
only the corresponding row's acknowledgment bit. -/
def HistoryRowExpected : Prop :=
  ∀ (base : Word) (s : State),
    s.status = .Running → s.pc = addr base 0xc0 → reg s 10#5 ≠ 0#64 →
    (∀ j : Fin 7, code base s.mem (0xc0 + 4 * j.val)) →
    (∀ j : Fin 9, code base s.mem (historySearch.entry + 4 * j.val)) →
    (∀ j : Fin 5, code base s.mem (0x100 + 4 * j.val)) →
    s.mem.canRead (historyInfo s) 8 = true →
    (historyRowSpace s = reg s 20#5 → s.mem.canRead (reg s 9#5) 8 = true) →
    (∀ index < (reg s 22#5).toNat,
      s.mem.canRead (rangeAddress (reg s 21#5) index) 8 = true ∧
      s.mem.canRead (rangeAddress (reg s 21#5) index + 8#64) 8 = true) →
    (historyMatch s = true → s.mem.canWrite (historyInfo s) 8 = true ∧ historyCodeApart base s) →
    ∃ t events, Fetched (program base) s events t ∧
      t.pc = addr base 0xc0 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = (if historyMatch s then
        s.mem.write64 (historyInfo s) (s.mem.read64 (historyInfo s) ||| 4) else s.mem) ∧
      reg t 9#5 = reg s 9#5 + 24 ∧ reg t 10#5 = reg s 10#5 - 1 ∧
      reg t 20#5 = reg s 20#5 ∧ reg t 21#5 = reg s 21#5 ∧ reg t 22#5 = reg s 22#5 ∧
      events.length ≤ 9 * (reg s 22#5).toNat + 14

def markRow (m : Memory) (row space ranges count : Word) : Memory :=
  let info := row + 16
  let packed := m.read64 info
  if (packed &&& 3) = space ∧ (firstRange m ranges (m.read64 row) 0 count.toNat).isSome then
    m.write64 info (packed ||| 4)
  else m

def markHistory (space ranges count : Word) : Nat → Word → Memory → Memory
  | 0, _, m => m
  | fuel + 1, row, m =>
    markHistory space ranges count fuel (row + 24) (markRow m row space ranges count)

/-- Layout obligations for each abstract memory before a row is visited.
The exhausted header needs its first instruction even for an empty history. -/
inductive HistorySafe (base space ranges count : Word) : Nat → Word → Memory → Prop where
  | exhausted {row m} : code base m 0xc0 → HistorySafe base space ranges count 0 row m
  | row {fuel row m} :
      (∀ j : Fin 7, code base m (0xc0 + 4 * j.val)) →
      (∀ j : Fin 9, code base m (historySearch.entry + 4 * j.val)) →
      (∀ j : Fin 5, code base m (0x100 + 4 * j.val)) →
      m.canRead (row + 16) 8 = true →
      (m.read64 (row + 16) &&& 3 = space → m.canRead row 8 = true) →
      (∀ index < count.toNat, m.canRead (rangeAddress ranges index) 8 = true ∧
        m.canRead (rangeAddress ranges index + 8#64) 8 = true) →
      (m.read64 (row + 16) &&& 3 = space →
        (firstRange m ranges (m.read64 row) 0 count.toNat).isSome = true →
        m.canWrite (row + 16) 8 = true ∧
        ∀ j : Fin 3, ∀ k < 4, ∀ l < 8,
          addr base (0x108 + 4 * j.val) + BitVec.ofNat 64 k ≠ row + 16 + BitVec.ofNat 64 l) →
      HistorySafe base space ranges count fuel (row + 24) (markRow m row space ranges count) →
      HistorySafe base space ranges count (fuel + 1) row m

def HistoryLoopExpected : Prop :=
  ∀ (base : Word) (s : State) (fuel : Nat),
    s.status = .Running → s.pc = addr base 0xc0 → (reg s 10#5).toNat = fuel →
    HistorySafe base (reg s 20#5) (reg s 21#5) (reg s 22#5) fuel (reg s 9#5) s.mem →
    ∃ t events, Fetched (program base) s events t ∧
      t.pc = addr base 0x114 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = markHistory (reg s 20#5) (reg s 21#5) (reg s 22#5) fuel (reg s 9#5) s.mem ∧
      reg t 10#5 = 0#64 ∧ reg t 20#5 = reg s 20#5 ∧
      reg t 21#5 = reg s 21#5 ∧ reg t 22#5 = reg s 22#5 ∧
      events.length ≤ (9 * (reg s 22#5).toNat + 14) * fuel + 1

/-- With no newly acknowledged records, leave directly or retime the first
Handshake validation event without touching PTO count or RTT. -/
def EmptyBatchExpected : Prop :=
  ∀ (base : Word) (s : State) (firstHandshake : Bool),
    s.status = .Running → s.pc = addr base 0x1d4 →
    reg s 25#5 = (if firstHandshake then 8#64 else 0#64) →
    (∀ j : Fin 4, code base s.mem (0x1d4 + 4 * j.val)) →
    code base s.mem 0x224 →
    ∃ t events, Fetched (program base) s events t ∧
      t.status = .Running ∧ t.pc = addr base (if firstHandshake then 0x2f4 else 0x300) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ (∀ r, r ≠ 9#5 → reg t r = reg s r) ∧
      events.length = (if firstHandshake then 5 else 1)

def recordInfo (s : State) : Word := s.mem.read64 (reg s 0#5 + 16#64)

/-- The live bit gates all remaining work on a primary-ring row. -/
def RecordLiveFilterExpected : Prop :=
  ∀ (base : Word) (s : State),
    s.status = .Running → s.pc = addr base 0x148 →
    (∀ j : Fin 3, code base s.mem (0x148 + 4 * j.val)) →
    s.mem.canRead (reg s 0#5 + 16#64) 8 = true →
    ∃ t events, Fetched (program base) s events t ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.pc = addr base (if recordInfo s &&& 0x1000000#64 = 0#64 then 0x118 else 0x154) ∧
      reg t 9#5 = recordInfo s ∧ (∀ r, r ≠ 9#5 → reg t r = reg s r) ∧ events.length = 3

def recordSpace (packed : Word) : Word := (packed >>> 16) &&& 255#64

def RecordSpaceFilterExpected : Prop :=
  ∀ (base : Word) (s : State),
    s.status = .Running → s.pc = addr base 0x154 →
    (∀ j : Fin 5, code base s.mem (0x154 + 4 * j.val)) →
    (recordSpace (reg s 9#5) = reg s 20#5 → s.mem.canRead (reg s 0#5) 8 = true) →
    ∃ t events, Fetched (program base) s events t ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.pc = addr base (if recordSpace (reg s 9#5) = reg s 20#5 then 0x168 else 0x118) ∧
      (∀ r, r ≠ 10#5 → r ≠ 11#5 → reg t r = reg s r) ∧
      (recordSpace (reg s 9#5) = reg s 20#5 →
        reg t 10#5 = s.mem.read64 (reg s 0#5) ∧ reg t 11#5 = 0#64) ∧
      events.length = (if recordSpace (reg s 9#5) = reg s 20#5 then 5 else 3)

def recordMatches (s : State) : Bool :=
  decide (recordInfo s &&& 0x1000000#64 ≠ 0#64 ∧ recordSpace (recordInfo s) = reg s 20#5) &&
    (firstRange s.mem (reg s 21#5) (s.mem.read64 (reg s 0#5)) 0 (reg s 22#5).toNat).isSome

/-- Once the row pointer is available, process the live and space filters and
search all ACK ranges. The hit exit is immediately before accounting. -/
def RecordMatchExpected : Prop :=
  ∀ (base : Word) (s : State),
    s.status = .Running → s.pc = addr base 0x148 →
    (∀ j : Fin 3, code base s.mem (0x148 + 4 * j.val)) →
    (∀ j : Fin 5, code base s.mem (0x154 + 4 * j.val)) →
    (∀ j : Fin 9, code base s.mem (recordSearch.entry + 4 * j.val)) →
    s.mem.canRead (reg s 0#5 + 16#64) 8 = true →
    (recordSpace (recordInfo s) = reg s 20#5 → s.mem.canRead (reg s 0#5) 8 = true) →
    (∀ index < (reg s 22#5).toNat,
      s.mem.canRead (rangeAddress (reg s 21#5) index) 8 = true ∧
      s.mem.canRead (rangeAddress (reg s 21#5) index + 8#64) 8 = true) →
    ∃ t events, Fetched (program base) s events t ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.pc = addr base (if recordMatches s then 0x18c else 0x118) ∧
      reg t 9#5 = recordInfo s ∧
      (∀ r, r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        reg t r = reg s r) ∧
      (recordMatches s = true → reg t 10#5 = s.mem.read64 (reg s 0#5)) ∧
      events.length ≤ 9 * (reg s 22#5).toNat + 10

/-- The post-scan latch must record both a newly ACKed largest packet and
an ACK-eliciting newly ACKed packet before reading the sample clocks. -/
def RTTFlagsExpected : Prop :=
  ∀ (base : Word) (s : State),
    s.status = .Running → s.pc = addr base 0x1d8 →
    (∀ j : Fin 3, code base s.mem (0x1d8 + 4 * j.val)) →
    ∃ t events, Fetched (program base) s events t ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.pc = addr base (if reg s 25#5 &&& 6#64 = 6#64 then 0x1e4 else 0x224) ∧
      (∀ r, r ≠ 9#5 → reg t r = reg s r) ∧ events.length = 3

/-- From the loaded clock values, reject the unset time sentinel and future send times. -/
def RTTClockExpected : Prop :=
  ∀ (base : Word) (s : State),
    s.status = .Running → s.pc = addr base 0x1ec →
    (∀ j : Fin 4, code base s.mem (0x1ec + 4 * j.val)) →
    ∃ t events, Fetched (program base) s events t ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.pc = addr base (if reg s 9#5 ≠ 18446744073709551615#64 ∧
        (reg s 10#5).toNat ≤ (reg s 9#5).toNat then 0x1fc else 0x224) ∧
      (∀ r, r ≠ 9#5 → reg t r = reg s r) ∧
      (reg s 9#5 ≠ 18446744073709551615#64 → reg t 9#5 = reg s 9#5 - reg s 10#5) ∧
      events.length = (if reg s 9#5 = 18446744073709551615#64 then 2 else 4)

def rttFlags (s : State) : Prop := reg s 25#5 &&& 6#64 = 6#64

def rttNow (s : State) : Word := s.mem.read64 (reg s 27#5 + 0xd0#64)
def rttSent (s : State) : Word := s.mem.read64 s.sp

def rttEligible (s : State) : Prop :=
  rttFlags s ∧ rttNow s ≠ 18446744073709551615#64 ∧ (rttSent s).toNat ≤ (rttNow s).toNat

instance (s : State) : Decidable (rttFlags s) := by unfold rttFlags; infer_instance

instance (s : State) : Decidable (rttEligible s) := by unfold rttEligible; infer_instance

def RTTGuardExpected : Prop :=
  ∀ (base : Word) (s : State),
    s.status = .Running → s.pc = addr base 0x1d8 →
    (∀ j : Fin 9, code base s.mem (0x1d8 + 4 * j.val)) →
    (rttFlags s → s.mem.canRead (reg s 27#5 + 0xd0#64) 8 = true ∧
      s.spAligned = true ∧ s.mem.canRead s.sp 8 = true) →
    ∃ t events, Fetched (program base) s events t ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.pc = addr base (if rttEligible s then 0x1fc else 0x224) ∧
      (∀ r, r ≠ 9#5 → r ≠ 10#5 → reg t r = reg s r) ∧
      (rttEligible s → reg t 9#5 = rttNow s - rttSent s) ∧ events.length ≤ 9

end Quic.OnAck.ARM64
