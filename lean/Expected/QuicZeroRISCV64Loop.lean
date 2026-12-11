import Expected.QuicZeroRISCV64RAM

noncomputable section
namespace Quic.Zero.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def setPCs (s : RAMMachine) (pc : Address) : RAMMachine := put (put s .nextPC pc) .PC pc

def advanceRegister (s : RAMMachine) (pc : Address) (reg : Register)
    (value : RegisterType reg) : RAMMachine := put (put (put s .nextPC pc) reg value) .PC pc

inductive Replay : RAMMachine → Nat → RAMMachine → Prop where
  | done (s : RAMMachine) : Replay s 0 s
  | step {s t u : RAMMachine} {n : Nat} :
      fetchedStep.run s = .ok true t → Replay t n u → Replay s (n + 1) u

structure Event where
  pc : Address
  read : Option (Address × Nat) := none
  write : Option (Address × Nat) := none

def observe (pc : Address) (inst : instruction) (s : RAMMachine) : Option Event :=
  match inst with
  | .LOAD (offset, .Regidx r, _, _, width) =>
      if r = 11 then (s.regs.get? .x11).map fun a => ⟨pc, some (a + sign_extend (m := 64) offset, width), none⟩
      else none
  | .STORE (offset, _, .Regidx r, width) =>
      if r = 10 then (s.regs.get? .x10).map fun a => ⟨pc, none, some (a + sign_extend (m := 64) offset, width)⟩
      else none
  | _ => some ⟨pc, none, none⟩

inductive ObservedReplay : RAMMachine → List Event → RAMMachine → Prop where
  | done (s : RAMMachine) : ObservedReplay s [] s
  | step {s t u : RAMMachine} {tail : List Event} {event : Event}
      {pc : Address} {width : Nat} {inst : instruction} :
      s.regs.get? .PC = some pc →
      fetchDecode.run s = .ok (some (width, inst)) s →
      observe pc inst s = some event →
      fetchedStep.run s = .ok true t →
      ObservedReplay t tail u → ObservedReplay s (event :: tail) u

structure LoopInput where
  entry : Address
  dst : Address
  physical : Address
  remaining : Address
  state : RAMMachine

namespace LoopInput

def storeState (p : LoopInput) (eight : Bool) :=
  setPCs p.state (p.entry + if eight then 8 else 20)

def dstState (p : LoopInput) (eight : Bool) :=
  let stage := put (p.storeState eight) .nextPC (p.entry + if eight then 12 else 24)
  let out := if eight then patchWord stage p.physical 0
    else patchRAM stage p.physical 0
  put out .PC (p.entry + if eight then 12 else 24)

def countState (p : LoopInput) (eight : Bool) :=
  advanceRegister (p.dstState eight) (p.entry + if eight then 14 else 26) .x10
    (p.dst + if eight then 8 else 1)

def jumpState (p : LoopInput) (eight : Bool) :=
  advanceRegister (p.countState eight) (p.entry + if eight then 16 else 28) .x11
    (p.remaining + if eight then -8 else -1)

def loopState (p : LoopInput) (eight : Bool) :=
  setPCs (p.jumpState eight) (p.entry + if eight then 4 else 18)

end LoopInput

structure WordLoopReady (p : LoopInput) (map : LinuxMapping) : Prop where
  count : p.state.regs.get? .x11 = some p.remaining
  width : p.state.regs.get? .x13 = some 8
  enough : 8 ≤ p.remaining.toNat
  dst : p.state.regs.get? .x10 = some p.dst
  dstAligned : p.dst.toNat % 8 = 0
  exitEven : Sail.BitVec.access ((p.entry + 4#64) + 14#64) 0 = 0#1
  loopEven : Sail.BitVec.access (p.entry + 4#64) 0 = 0#1
  guardLive : Live map p.state (p.entry + 4#64) 4
  storeLive : Live map (p.storeState true) (p.entry + 8#64) 8
  dstLive : Live map (p.dstState true) (p.entry + 12#64) 12
  countLive : Live map (p.countState true) (p.entry + 14#64) 14
  jumpLive : Live map (p.jumpState true) (p.entry + 16#64) 16
  writable : OrdinaryWordWrite (put (p.storeState true) .nextPC (p.entry + 12#64)) p.dst p.physical

def WordIterationExpected : Prop :=
  ∀ p map, WordLoopReady p map → Replay p.state 5 (p.loopState true)

structure ByteLoopReady (p : LoopInput) (map : LinuxMapping) : Prop where
  count : p.state.regs.get? .x11 = some p.remaining
  enough : p.remaining ≠ 0
  dst : p.state.regs.get? .x10 = some p.dst
  exitEven : Sail.BitVec.access ((p.entry + 18#64) + 12#64) 0 = 0#1
  loopEven : Sail.BitVec.access (p.entry + 18#64) 0 = 0#1
  guardLive : Live map p.state (p.entry + 18#64) 18
  storeLive : Live map (p.storeState false) (p.entry + 20#64) 20
  dstLive : Live map (p.dstState false) (p.entry + 24#64) 24
  countLive : Live map (p.countState false) (p.entry + 26#64) 26
  jumpLive : Live map (p.jumpState false) (p.entry + 28#64) 28
  writable : OrdinaryByteWrite (put (p.storeState false) .nextPC (p.entry + 24#64)) p.dst p.physical

def ByteIterationExpected : Prop :=
  ∀ p map, ByteLoopReady p map → Replay p.state 5 (p.loopState false)

def iterationEvents (entry dst : Address) (eight : Bool) : List Event :=
  if eight then
    [⟨entry + 4, none, none⟩, ⟨entry + 8, none, some (dst, 8)⟩,
      ⟨entry + 12, none, none⟩, ⟨entry + 14, none, none⟩, ⟨entry + 16, none, none⟩]
  else
    [⟨entry + 18, none, none⟩, ⟨entry + 20, none, some (dst, 1)⟩,
      ⟨entry + 24, none, none⟩, ⟨entry + 26, none, none⟩, ⟨entry + 28, none, none⟩]

def ObservedIterationExpected : Prop :=
  (∀ p map, WordLoopReady p map →
    ObservedReplay p.state (iterationEvents p.entry p.dst true) (p.loopState true)) ∧
  (∀ p map, ByteLoopReady p map →
    ObservedReplay p.state (iterationEvents p.entry p.dst false) (p.loopState false))

def needsTransfer (p : LoopInput) (eight : Bool) : Prop :=
  if eight then 8 ≤ p.remaining.toNat else p.remaining ≠ 0

instance (p : LoopInput) (eight : Bool) : Decidable (needsTransfer p eight) := by
  unfold needsTransfer
  split <;> infer_instance

def nextInput (physicalAt : Address → Address) (p : LoopInput)
    (eight : Bool) : LoopInput :=
  let step : Address := if eight then 8 else 1
  { entry := p.entry, dst := p.dst + step
    physical := physicalAt (p.dst + step), remaining := p.remaining - step, state := p.loopState eight }

def enterTail (p : LoopInput) : LoopInput := {p with state := setPCs p.state (p.entry + 18#64)}

inductive Reachable (map : LinuxMapping) (physicalAt : Address → Address) (start : LoopInput)
    (eight : Bool) : LoopInput → Bool → Prop where
  | initial : Reachable map physicalAt start eight start eight
  | transfer {p : LoopInput} {phase : Bool} :
      Reachable map physicalAt start eight p phase → needsTransfer p phase →
      Reachable map physicalAt start eight (nextInput physicalAt p phase) phase
  | enterBytes {p : LoopInput} :
      Reachable map physicalAt start eight p true → ¬ needsTransfer p true →
      Reachable map physicalAt start eight (enterTail p) false

/-- Per-state code and ordinary RAM access grants supplied by the platform over
the pure register/memory states reachable in the two zeroing phases. -/
structure LoopGrants (map : LinuxMapping) (physicalAt : Address → Address) (start : LoopInput)
    (eight : Bool) (target : Address) : Prop where
  word : ∀ p, Reachable map physicalAt start eight p true → needsTransfer p true → WordLoopReady p map
  byte : ∀ p, Reachable map physicalAt start eight p false → needsTransfer p false → ByteLoopReady p map
  leaveWords : ∀ p, Reachable map physicalAt start eight p true → ¬ needsTransfer p true →
    Live map p.state (p.entry + 4#64) 4 ∧ p.state.regs.get? .x11 = some p.remaining ∧
    p.state.regs.get? .x13 = some 8 ∧ Sail.BitVec.access (p.entry + 18#64) 0 = 0#1
  finishBytes : ∀ p, Reachable map physicalAt start eight p false → ¬ needsTransfer p false →
    let status := setPCs p.state (p.entry + 30#64)
    let leave := advanceRegister status (p.entry + 32#64) .x10 0
    Live map p.state (p.entry + 18#64) 18 ∧ p.state.regs.get? .x11 = some p.remaining ∧
    Sail.BitVec.access (p.entry + 30#64) 0 = 0#1 ∧ Live map status (p.entry + 30#64) 30 ∧
    Live map leave (p.entry + 32#64) 32 ∧ leave.regs.get? .x1 = some target

def LoopTerminationExpected : Prop :=
  ∀ map physicalAt (start : LoopInput) eight target,
    Sail.BitVec.access target 0 = 0#1 →
    LoopGrants map physicalAt start eight target →
    ∃ n out, Replay start.state n out ∧ n ≤ 5 * start.remaining.toNat + (if eight then 4 else 3) ∧
      out.regs.get? .PC = some target ∧ out.regs.get? .x10 = some 0

structure EntryInput where
  entry : Address
  dst : Address
  countPointer : Address
  state : RAMMachine

namespace EntryInput

def remaining (p : EntryInput) (map : LinuxMapping) := mappedBytes map p.countPointer 8

def loaded (p : EntryInput) (map : LinuxMapping) :=
  advanceRegister p.state (p.entry + 2#64) .x11 (p.remaining map)

def initialized (p : EntryInput) (map : LinuxMapping) :=
  advanceRegister (p.loaded map) (p.entry + 4#64) .x13 8

def start (p : EntryInput) (map : LinuxMapping) (physicalAt : Address → Address) : LoopInput :=
  ⟨p.entry, p.dst, physicalAt p.dst, p.remaining map, p.initialized map⟩

end EntryInput

structure EntryReady (p : EntryInput) (map : LinuxMapping) : Prop where
  dst : p.state.regs.get? .x10 = some p.dst
  countPtr : p.state.regs.get? .x11 = some p.countPointer
  alignedCount : p.countPointer.toNat % 8 = 0
  countGrant : ReadGrant map (put p.state .nextPC (p.entry + 2#64)) p.countPointer 8
  entryLive : Live map p.state p.entry 0
  widthLive : Live map (p.loaded map) (p.entry + 2#64) 2

def EntryExpected : Prop :=
  ∀ p map physicalAt, EntryReady p map →
    Replay p.state 2 (p.start map physicalAt).state

def CallTerminationExpected : Prop :=
  ∀ p map physicalAt target, EntryReady p map →
    Sail.BitVec.access target 0 = 0#1 →
    LoopGrants map physicalAt (p.start map physicalAt) true target →
    ∃ n out, Replay p.state n out ∧ n ≤ 5 * (p.remaining map).toNat + 6 ∧
      out.regs.get? .PC = some target ∧ out.regs.get? .x10 = some 0

def destinationAt (base : Address) (physicalAt : Address → Address) (i : Nat) : Address :=
  physicalAt (base + BitVec.ofNat 64 i)

structure DestinationPlacement (p : EntryInput) (map : LinuxMapping)
    (physicalAt : Address → Address) : Prop where
  distinct : ∀ i j, i < (p.remaining map).toNat → j < (p.remaining map).toNat →
    i ≠ j → destinationAt p.dst physicalAt i ≠ destinationAt p.dst physicalAt j
  words : ∀ q, Reachable map physicalAt (p.start map physicalAt) true q true →
    needsTransfer q true →
    ∀ j, j < 8 → physicalAt (q.dst + BitVec.ofNat 64 j) = q.physical + BitVec.ofNat 64 j

def Snapshot (p : EntryInput) (map : LinuxMapping) (physicalAt : Address → Address)
    (out : RAMMachine) : Prop :=
  (∀ i, i < (p.remaining map).toNat →
    out.mem[(destinationAt p.dst physicalAt i).toNat]? =
      some 0) ∧
  (∀ index : Nat, (∀ i, i < (p.remaining map).toNat → index ≠ (destinationAt p.dst physicalAt i).toNat) →
    out.mem[index]? = p.state.mem[index]?)

def FunctionalExpected : Prop :=
  ∀ p map physicalAt target, EntryReady p map →
    Sail.BitVec.access target 0 = 0#1 →
    LoopGrants map physicalAt (p.start map physicalAt) true target →
    DestinationPlacement p map physicalAt →
    ∃ n out, Replay p.state n out ∧ n ≤ 5 * (p.remaining map).toNat + 6 ∧
      out.regs.get? .PC = some target ∧ out.regs.get? .x10 = some 0 ∧ Snapshot p map physicalAt out

def ZeroScratch (reg : Register) : Prop :=
  reg = .PC ∨ reg = .nextPC ∨ reg = .x10 ∨ reg = .x11 ∨ reg = .x13

def RegistersPreserved (before after : RAMMachine) : Prop :=
  ∀ reg, ¬ ZeroScratch reg → after.regs.get? reg = before.regs.get? reg

def FramedExpected : Prop :=
  ∀ p map physicalAt target, EntryReady p map →
    Sail.BitVec.access target 0 = 0#1 →
    LoopGrants map physicalAt (p.start map physicalAt) true target →
    DestinationPlacement p map physicalAt →
    ∃ n out, Replay p.state n out ∧ n ≤ 5 * (p.remaining map).toNat + 6 ∧
      out.regs.get? .PC = some target ∧ out.regs.get? .x10 = some 0 ∧ Snapshot p map physicalAt out ∧ RegistersPreserved p.state out

def loopEvents (entry dst : Address) (count : Nat) (eight : Bool) : List Event :=
  let width := if eight then 8 else 1
  if width ≤ count then
    iterationEvents entry dst eight ++
      loopEvents entry (dst + BitVec.ofNat 64 width) (count - width) eight
  else if eight then
    ⟨entry + 4, none, none⟩ :: loopEvents entry dst count false
  else
    [⟨entry + 18, none, none⟩, ⟨entry + 30, none, none⟩, ⟨entry + 32, none, none⟩]
termination_by 2 * count + if eight then 1 else 0
decreasing_by
  · cases eight <;> simp [width] at * <;> omega
  · simp_all

def entryEvents (p : EntryInput) : List Event :=
  [⟨p.entry, some (p.countPointer, 8), none⟩, ⟨p.entry + 2, none, none⟩]

def callEvents (p : EntryInput) (map : LinuxMapping) : List Event :=
  entryEvents p ++ loopEvents p.entry p.dst (p.remaining map).toNat true

def ObservedCallExpected : Prop :=
  ∀ p map physicalAt target, EntryReady p map →
    Sail.BitVec.access target 0 = 0#1 →
    LoopGrants map physicalAt (p.start map physicalAt) true target →
    DestinationPlacement p map physicalAt →
    let events := callEvents p map
    ∃ out, ObservedReplay p.state events out ∧ events.length ≤ 5 * (p.remaining map).toNat + 6 ∧
      out.regs.get? .PC = some target ∧ out.regs.get? .x10 = some 0 ∧
      Snapshot p map physicalAt out ∧ RegistersPreserved p.state out

end Quic.Zero.RISCV64
