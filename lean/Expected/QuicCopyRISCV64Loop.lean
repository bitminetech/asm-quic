import Expected.QuicCopyRISCV64RAM

noncomputable section
namespace Quic.Copy.RISCV64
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
      let register := if r = 11 then some Register.x11 else if r = 12 then some Register.x12 else none
      match register with
      | some .x11 => (s.regs.get? .x11).map fun a => ⟨pc, some (a + sign_extend (m := 64) offset, width), none⟩
      | some .x12 => (s.regs.get? .x12).map fun a => ⟨pc, some (a + sign_extend (m := 64) offset, width), none⟩
      | _ => none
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
  src : Address
  physical : Address
  remaining : Address
  state : RAMMachine

namespace LoopInput

def loadState (p : LoopInput) (eight : Bool) :=
  setPCs p.state (p.entry + if eight then 16 else 30)

def transferred (p : LoopInput) (map : LinuxMapping) (eight : Bool) : Address :=
  if eight then mappedBytes map p.src 8 else (mappedBytes map p.src 1).zeroExtend 64

def storeState (p : LoopInput) (map : LinuxMapping) (eight : Bool) :=
  advanceRegister (p.loadState eight) (p.entry + if eight then 18 else 34) .x15 (p.transferred map eight)

def dstState (p : LoopInput) (map : LinuxMapping) (eight : Bool) :=
  let stage := put (p.storeState map eight) .nextPC (p.entry + if eight then 20 else 38)
  let out := if eight then patchWord stage p.physical (p.transferred map eight)
    else patchRAM stage p.physical ((p.transferred map eight).truncate 8)
  put out .PC (p.entry + if eight then 20 else 38)

def srcState (p : LoopInput) (map : LinuxMapping) (eight : Bool) :=
  advanceRegister (p.dstState map eight) (p.entry + if eight then 22 else 40) .x10
    (p.dst + if eight then 8 else 1)

def countState (p : LoopInput) (map : LinuxMapping) (eight : Bool) :=
  advanceRegister (p.srcState map eight) (p.entry + if eight then 24 else 42) .x11
    (p.src + if eight then 8 else 1)

def jumpState (p : LoopInput) (map : LinuxMapping) (eight : Bool) :=
  advanceRegister (p.countState map eight) (p.entry + if eight then 26 else 44) .x12
    (p.remaining + if eight then -8 else -1)

def loopState (p : LoopInput) (map : LinuxMapping) (eight : Bool) :=
  setPCs (p.jumpState map eight) (p.entry + if eight then 12 else 28)

end LoopInput

structure WordLoopReady (p : LoopInput) (map : LinuxMapping) : Prop where
  count : p.state.regs.get? .x12 = some p.remaining
  width : p.state.regs.get? .x14 = some 8
  enough : 8 ≤ p.remaining.toNat
  src : p.state.regs.get? .x11 = some p.src
  dst : p.state.regs.get? .x10 = some p.dst
  srcAligned : p.src.toNat % 8 = 0
  dstAligned : p.dst.toNat % 8 = 0
  exitEven : Sail.BitVec.access ((p.entry + 12#64) + 16#64) 0 = 0#1
  loopEven : Sail.BitVec.access (p.entry + 12#64) 0 = 0#1
  guardLive : Live map p.state (p.entry + 12#64) 12
  loadLive : Live map (p.loadState true) (p.entry + 16#64) 16
  storeLive : Live map (p.storeState map true) (p.entry + 18#64) 18
  dstLive : Live map (p.dstState map true) (p.entry + 20#64) 20
  srcLive : Live map (p.srcState map true) (p.entry + 22#64) 22
  countLive : Live map (p.countState map true) (p.entry + 24#64) 24
  jumpLive : Live map (p.jumpState map true) (p.entry + 26#64) 26
  readable : ReadGrant map (put (p.loadState true) .nextPC (p.entry + 18#64)) p.src 8
  writable : OrdinaryWordWrite (put (p.storeState map true) .nextPC (p.entry + 20#64)) p.dst p.physical

def WordIterationExpected : Prop :=
  ∀ p map, WordLoopReady p map → Replay p.state 7 (p.loopState map true)

structure ByteLoopReady (p : LoopInput) (map : LinuxMapping) : Prop where
  count : p.state.regs.get? .x12 = some p.remaining
  enough : p.remaining ≠ 0
  src : p.state.regs.get? .x11 = some p.src
  dst : p.state.regs.get? .x10 = some p.dst
  exitEven : Sail.BitVec.access ((p.entry + 28#64) + 18#64) 0 = 0#1
  loopEven : Sail.BitVec.access (p.entry + 28#64) 0 = 0#1
  guardLive : Live map p.state (p.entry + 28#64) 28
  loadLive : Live map (p.loadState false) (p.entry + 30#64) 30
  storeLive : Live map (p.storeState map false) (p.entry + 34#64) 34
  dstLive : Live map (p.dstState map false) (p.entry + 38#64) 38
  srcLive : Live map (p.srcState map false) (p.entry + 40#64) 40
  countLive : Live map (p.countState map false) (p.entry + 42#64) 42
  jumpLive : Live map (p.jumpState map false) (p.entry + 44#64) 44
  readable : ReadGrant map (put (p.loadState false) .nextPC (p.entry + 34#64)) p.src 1
  writable : OrdinaryByteWrite (put (p.storeState map false) .nextPC (p.entry + 38#64)) p.dst p.physical

def ByteIterationExpected : Prop :=
  ∀ p map, ByteLoopReady p map → Replay p.state 7 (p.loopState map false)

def iterationEvents (entry src dst : Address) (eight : Bool) : List Event :=
  if eight then
    [⟨entry + 12, none, none⟩, ⟨entry + 16, some (src, 8), none⟩,
      ⟨entry + 18, none, some (dst, 8)⟩, ⟨entry + 20, none, none⟩,
      ⟨entry + 22, none, none⟩, ⟨entry + 24, none, none⟩, ⟨entry + 26, none, none⟩]
  else
    [⟨entry + 28, none, none⟩, ⟨entry + 30, some (src, 1), none⟩,
      ⟨entry + 34, none, some (dst, 1)⟩, ⟨entry + 38, none, none⟩,
      ⟨entry + 40, none, none⟩, ⟨entry + 42, none, none⟩, ⟨entry + 44, none, none⟩]

def ObservedIterationExpected : Prop :=
  (∀ p map, WordLoopReady p map →
    ObservedReplay p.state (iterationEvents p.entry p.src p.dst true) (p.loopState map true)) ∧
  (∀ p map, ByteLoopReady p map →
    ObservedReplay p.state (iterationEvents p.entry p.src p.dst false) (p.loopState map false))

def needsTransfer (p : LoopInput) (eight : Bool) : Prop :=
  if eight then 8 ≤ p.remaining.toNat else p.remaining ≠ 0

instance (p : LoopInput) (eight : Bool) : Decidable (needsTransfer p eight) := by
  unfold needsTransfer
  split <;> infer_instance

def nextInput (map : LinuxMapping) (physicalAt : Address → Address) (p : LoopInput)
    (eight : Bool) : LoopInput :=
  let step : Address := if eight then 8 else 1
  { entry := p.entry, src := p.src + step, dst := p.dst + step
    physical := physicalAt (p.dst + step), remaining := p.remaining - step, state := p.loopState map eight }

def enterTail (p : LoopInput) : LoopInput := {p with state := setPCs p.state (p.entry + 28#64)}

inductive Reachable (map : LinuxMapping) (physicalAt : Address → Address) (start : LoopInput)
    (eight : Bool) : LoopInput → Bool → Prop where
  | initial : Reachable map physicalAt start eight start eight
  | transfer {p : LoopInput} {phase : Bool} :
      Reachable map physicalAt start eight p phase → needsTransfer p phase →
      Reachable map physicalAt start eight (nextInput map physicalAt p phase) phase
  | enterBytes {p : LoopInput} :
      Reachable map physicalAt start eight p true → ¬ needsTransfer p true →
      Reachable map physicalAt start eight (enterTail p) false

/-- Per-state code and ordinary RAM access grants supplied by the platform over
the pure register/memory states reachable in the two copy phases. -/
structure LoopGrants (map : LinuxMapping) (physicalAt : Address → Address) (start : LoopInput)
    (eight : Bool) (target : Address) : Prop where
  word : ∀ p, Reachable map physicalAt start eight p true → needsTransfer p true → WordLoopReady p map
  byte : ∀ p, Reachable map physicalAt start eight p false → needsTransfer p false → ByteLoopReady p map
  leaveWords : ∀ p, Reachable map physicalAt start eight p true → ¬ needsTransfer p true →
    Live map p.state (p.entry + 12#64) 12 ∧ p.state.regs.get? .x12 = some p.remaining ∧
    p.state.regs.get? .x14 = some 8 ∧ Sail.BitVec.access (p.entry + 28#64) 0 = 0#1
  finishBytes : ∀ p, Reachable map physicalAt start eight p false → ¬ needsTransfer p false →
    let status := setPCs p.state (p.entry + 46#64)
    let leave := advanceRegister status (p.entry + 48#64) .x10 0
    Live map p.state (p.entry + 28#64) 28 ∧ p.state.regs.get? .x12 = some p.remaining ∧
    Sail.BitVec.access (p.entry + 46#64) 0 = 0#1 ∧ Live map status (p.entry + 46#64) 46 ∧
    Live map leave (p.entry + 48#64) 48 ∧ leave.regs.get? .x1 = some target

def LoopTerminationExpected : Prop :=
  ∀ map physicalAt (start : LoopInput) eight target,
    Sail.BitVec.access target 0 = 0#1 →
    LoopGrants map physicalAt start eight target →
    ∃ n out, Replay start.state n out ∧ n ≤ 7 * start.remaining.toNat + (if eight then 4 else 3) ∧
      out.regs.get? .PC = some target ∧ out.regs.get? .x10 = some 0

structure EntryInput where
  entry : Address
  dst : Address
  src : Address
  countPointer : Address
  state : RAMMachine

namespace EntryInput

def remaining (p : EntryInput) (map : LinuxMapping) := mappedBytes map p.countPointer 8

def loaded (p : EntryInput) (map : LinuxMapping) :=
  advanceRegister p.state (p.entry + 2#64) .x12 (p.remaining map)

def maskState (p : EntryInput) (map : LinuxMapping) :=
  advanceRegister (p.loaded map) (p.entry + 6#64) .x13 (p.dst ||| p.src)

def guardState (p : EntryInput) (map : LinuxMapping) :=
  advanceRegister (p.maskState map) (p.entry + 8#64) .x13 ((p.dst ||| p.src) &&& 7)

def eight (p : EntryInput) : Bool := ((p.dst ||| p.src) &&& 7) == 0

def widthState (p : EntryInput) (map : LinuxMapping) :=
  setPCs (p.guardState map) (p.entry + 10#64)

def initialized (p : EntryInput) (map : LinuxMapping) :=
  if p.eight then advanceRegister (p.widthState map) (p.entry + 12#64) .x14 8
  else setPCs (p.guardState map) (p.entry + 28#64)

def start (p : EntryInput) (map : LinuxMapping) (physicalAt : Address → Address) : LoopInput :=
  ⟨p.entry, p.dst, p.src, physicalAt p.dst, p.remaining map, p.initialized map⟩

end EntryInput

structure EntryReady (p : EntryInput) (map : LinuxMapping) : Prop where
  dst : p.state.regs.get? .x10 = some p.dst
  src : p.state.regs.get? .x11 = some p.src
  countPtr : p.state.regs.get? .x12 = some p.countPointer
  alignedCount : p.countPointer.toNat % 8 = 0
  countGrant : ReadGrant map (put p.state .nextPC (p.entry + 2#64)) p.countPointer 8
  entryLive : Live map p.state p.entry 0
  combineLive : Live map (p.loaded map) (p.entry + 2#64) 2
  maskLive : Live map (p.maskState map) (p.entry + 6#64) 6
  guardLive : Live map (p.guardState map) (p.entry + 8#64) 8
  byteEven : Sail.BitVec.access (p.entry + 28#64) 0 = 0#1
  wordLive : p.eight = true → Live map (p.widthState map) (p.entry + 10#64) 10

def EntryExpected : Prop :=
  ∀ p map physicalAt, EntryReady p map →
    Replay p.state (if p.eight then 5 else 4) (p.start map physicalAt).state

def CallTerminationExpected : Prop :=
  ∀ p map physicalAt target, EntryReady p map →
    Sail.BitVec.access target 0 = 0#1 →
    LoopGrants map physicalAt (p.start map physicalAt) p.eight target →
    ∃ n out, Replay p.state n out ∧ n ≤ 7 * (p.remaining map).toNat + 9 ∧
      out.regs.get? .PC = some target ∧ out.regs.get? .x10 = some 0

def destinationAt (base : Address) (physicalAt : Address → Address) (i : Nat) : Address :=
  physicalAt (base + BitVec.ofNat 64 i)

structure DestinationPlacement (p : EntryInput) (map : LinuxMapping)
    (physicalAt : Address → Address) : Prop where
  distinct : ∀ i j, i < (p.remaining map).toNat → j < (p.remaining map).toNat →
    i ≠ j → destinationAt p.dst physicalAt i ≠ destinationAt p.dst physicalAt j
  words : ∀ q, Reachable map physicalAt (p.start map physicalAt) p.eight q true →
    needsTransfer q true →
    ∀ j, j < 8 → physicalAt (q.dst + BitVec.ofNat 64 j) = q.physical + BitVec.ofNat 64 j

def Snapshot (p : EntryInput) (map : LinuxMapping) (physicalAt : Address → Address)
    (out : RAMMachine) : Prop :=
  (∀ i, i < (p.remaining map).toNat →
    out.mem[(destinationAt p.dst physicalAt i).toNat]? =
      some (map.byteAt (p.src + BitVec.ofNat 64 i))) ∧
  (∀ index : Nat, (∀ i, i < (p.remaining map).toNat → index ≠ (destinationAt p.dst physicalAt i).toNat) →
    out.mem[index]? = p.state.mem[index]?)

def FunctionalExpected : Prop :=
  ∀ p map physicalAt target, EntryReady p map →
    Sail.BitVec.access target 0 = 0#1 →
    LoopGrants map physicalAt (p.start map physicalAt) p.eight target →
    DestinationPlacement p map physicalAt →
    ∃ n out, Replay p.state n out ∧ n ≤ 7 * (p.remaining map).toNat + 9 ∧
      out.regs.get? .PC = some target ∧ out.regs.get? .x10 = some 0 ∧ Snapshot p map physicalAt out

def CopyScratch (reg : Register) : Prop :=
  reg = .PC ∨ reg = .nextPC ∨ reg = .x10 ∨ reg = .x11 ∨
    reg = .x12 ∨ reg = .x13 ∨ reg = .x14 ∨ reg = .x15

def RegistersPreserved (before after : RAMMachine) : Prop :=
  ∀ reg, ¬ CopyScratch reg → after.regs.get? reg = before.regs.get? reg

def FramedExpected : Prop :=
  ∀ p map physicalAt target, EntryReady p map →
    Sail.BitVec.access target 0 = 0#1 →
    LoopGrants map physicalAt (p.start map physicalAt) p.eight target →
    DestinationPlacement p map physicalAt →
    ∃ n out, Replay p.state n out ∧ n ≤ 7 * (p.remaining map).toNat + 9 ∧
      out.regs.get? .PC = some target ∧ out.regs.get? .x10 = some 0 ∧ Snapshot p map physicalAt out ∧ RegistersPreserved p.state out

def loopEvents (entry src dst : Address) (count : Nat) (eight : Bool) : List Event :=
  let width := if eight then 8 else 1
  if width ≤ count then
    iterationEvents entry src dst eight ++
      loopEvents entry (src + BitVec.ofNat 64 width) (dst + BitVec.ofNat 64 width) (count - width) eight
  else if eight then
    ⟨entry + 12, none, none⟩ :: loopEvents entry src dst count false
  else
    [⟨entry + 28, none, none⟩, ⟨entry + 46, none, none⟩, ⟨entry + 48, none, none⟩]
termination_by 2 * count + if eight then 1 else 0
decreasing_by
  · cases eight <;> simp [width] at * <;> omega
  · simp_all

def entryEvents (p : EntryInput) : List Event :=
  [⟨p.entry, some (p.countPointer, 8), none⟩, ⟨p.entry + 2, none, none⟩,
    ⟨p.entry + 6, none, none⟩, ⟨p.entry + 8, none, none⟩] ++
    if p.eight then [⟨p.entry + 10, none, none⟩] else []

def callEvents (p : EntryInput) (map : LinuxMapping) : List Event :=
  entryEvents p ++ loopEvents p.entry p.src p.dst (p.remaining map).toNat p.eight

def ObservedCallExpected : Prop :=
  ∀ p map physicalAt target, EntryReady p map →
    Sail.BitVec.access target 0 = 0#1 →
    LoopGrants map physicalAt (p.start map physicalAt) p.eight target →
    DestinationPlacement p map physicalAt →
    let events := callEvents p map
    ∃ out, ObservedReplay p.state events out ∧ events.length ≤ 7 * (p.remaining map).toNat + 9 ∧
      out.regs.get? .PC = some target ∧ out.regs.get? .x10 = some 0 ∧
      Snapshot p map physicalAt out ∧ RegistersPreserved p.state out

end Quic.Copy.RISCV64
