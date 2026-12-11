import Expected.QuicRingTidyRVFull

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

abbrev TraceEvent := Address × Nat × Option (Address × Nat) × Option (Address × Nat)

def eventWidth (offset : Nat) : Nat := if offset = 8 ∨ offset = 26 then 4 else 2

def event (base : Address) (offset : Nat) (read write : Option (Address × Nat) := none) : TraceEvent :=
  (scanPC base offset, eventWidth offset, read, write)

def operand (s : RAMMachine) (reg : regidx) (offset : Address) : Option (Address × Nat) :=
  match (rX_bits reg).run s with
  | .ok a _ => some (a + offset, 8)
  | .error _ _ => none

/-- The architectural instruction address and width, plus its virtual data access.
The operand is read at the same pre-execution stage as the Sail handler. -/
def observe (base : Address) (s : RAMMachine) : Option TraceEvent := do
  let pc ← s.regs.get? .PC
  let i := (pc - base).toNat
  let stage := put s .nextPC (pc + BitVec.ofNat 64 (eventWidth i))
  let read := match i with
    | 0 => operand stage (r 10) 0
    | 2 => operand stage (r 10) 8
    | 4 => operand stage (r 10) 16
    | 14 => operand stage (r 15) 16
    | _ => none
  let write := match i with
    | 34 => operand stage (r 10) 8
    | 36 => operand stage (r 10) 16
    | _ => none
  return (pc, eventWidth i, read, write)

inductive Fetched (base : Address) (exec : instruction → SailM ExecutionResult) :
    List TraceEvent → RAMMachine → RAMMachine → Prop where
  | done (s : RAMMachine) : Fetched base exec [] s s
  | next {e : TraceEvent} {tail : List TraceEvent} {s t after : RAMMachine}
      (observation : observe base s = some e)
      (step : (retireFetched exec).run s = .ok true t)
      (rest : Fetched base exec tail t after) :
      Fetched base exec (e :: tail) s after

def prefixEvents (c : Call) : List TraceEvent :=
  [event c.base 0 (some (c.metadata + 0, 8)) none,
   event c.base 2 (some (c.metadata + 8, 8)) none,
   event c.base 4 (some (c.metadata + 16, 8)) none]

def suffixEvents (c : Call) : List TraceEvent :=
  [event c.base 34 none (some (c.metadata + 8, 8)),
   event c.base 36 none (some (c.metadata + 16, 8)),
   event c.base 38 none none, event c.base 40 none none]

def probeEvents (base address : Address) : List TraceEvent :=
  [event base 6 none none, event base 8 none none, event base 12 none none,
   event base 14 (some (address + 16, 8)) none, event base 16 none none,
   event base 18 none none, event base 20 none none]

def retireEvents (base : Address) (wraps : Bool) : List TraceEvent :=
  [event base 22 none none, event base 24 none none, event base 26 none none] ++
  if wraps then [event base 30 none none, event base 32 none none] else []

def scanEvents (base ring : Address) (active : Nat → Bool)
    (capacity head : Nat) : Nat → List TraceEvent
  | 0 => [event base 6 none none]
  | count + 1 =>
    probeEvents base ((BitVec.ofNat 64 head <<< 7) + ring) ++
      if active head then []
      else retireEvents base (head + 1 == capacity) ++
        scanEvents base ring active capacity (advanceHead capacity head) count

def Call.scanEvents (c : Call) : List TraceEvent :=
  Quic.RingTidy.RISCV64.scanEvents c.base c.records (mappedLive c.mapping c.records)
    c.capacity.toNat c.head.toNat c.count.toNat

def ScanTraceExpected : Prop :=
  ∀ (mapping : LinuxMapping) (initial s : RAMMachine) (base ring capacity head count : Address),
    ScanPlatform mapping initial base ring capacity →
    ScanFrame initial s →
    s.regs.get? .PC = some (scanPC base 6) →
    s.regs.get? .x11 = some ring →
    s.regs.get? .x12 = some capacity →
    s.regs.get? .x13 = some head →
    s.regs.get? .x14 = some count →
    head.toNat < capacity.toNat →
    let refHead := nextHead (mappedLive mapping ring) capacity.toNat head.toNat count.toNat
    let refCount := nextCount (mappedLive mapping ring) capacity.toNat head.toNat count.toNat
    ∃ steps after, (scanLoop base (count.toNat + 1)).run s = .ok (some steps) after ∧
      steps ≤ 12 * count.toNat + 7 ∧ ScanFrame initial after ∧
      after.regs.get? .PC = some (scanPC base 34) ∧
      after.regs.get? .x13 = some (BitVec.ofNat 64 refHead) ∧
      after.regs.get? .x14 = some (BitVec.ofNat 64 refCount) ∧
      Fetched base executeScan (scanEvents base ring (mappedLive mapping ring)
        capacity.toNat head.toNat count.toNat) s after

def TraceExecutionExpected : Prop :=
  ∀ (c : Call), FullEntry c →
    ∃ steps afterScan after,
      c.run.run c.entry = .ok (some steps) after ∧
      Fetched c.base executePrefix (prefixEvents c) c.entry c.prefix ∧
      Fetched c.base executeScan c.scanEvents c.prefix afterScan ∧
      Fetched c.base executeSuffix (suffixEvents c) afterScan after ∧
      after.regs.get? .PC = some c.target

def PublicEqual (c d : Call) : Prop :=
  c.base = d.base ∧ c.metadata = d.metadata ∧ c.records = d.records ∧
  c.target = d.target ∧ c.capacity = d.capacity ∧ c.head = d.head ∧ c.count = d.count ∧
  (∀ i, i < c.capacity.toNat →
    mappedLive c.mapping c.records i = mappedLive d.mapping d.records i)

def TraceNoninterferenceExpected : Prop :=
  ∀ (c d : Call), FullEntry c → FullEntry d → PublicEqual c d →
    ∃ pre scan post leftScan rightScan left right,
      Fetched c.base executePrefix pre c.entry c.prefix ∧
      Fetched d.base executePrefix pre d.entry d.prefix ∧
      Fetched c.base executeScan scan c.prefix leftScan ∧
      Fetched d.base executeScan scan d.prefix rightScan ∧
      Fetched c.base executeSuffix post leftScan left ∧
      Fetched d.base executeSuffix post rightScan right ∧
      left.regs.get? .PC = some c.target ∧ right.regs.get? .PC = some c.target

end Quic.RingTidy.RISCV64
