import Expected.QuicEqualRISCV64Call

noncomputable section
namespace Quic.Equal.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Registered
open Quic.Baseline
open Quic.Put24.Contract (Load)

structure PlatformState where
  cpu : RAMMachine
  mapping : LinuxMapping
  physical : Address → Address
  footprint : Nat → Prop

def view (s : PlatformState) : ByteMemory :=
  fun a => (s.cpu.mem[(s.physical a).toNat]?).getD 0

/-- Bind board permission metadata to the entry guest's live RAM. -/
def guestMapping (s : PlatformState) : LinuxMapping :=
  {s.mapping with byteAt := view s}

def word (s : PlatformState) (p : Address) : Address :=
  mappedBytes (guestMapping s) p 8

def key (load : Load .linuxRV) (s : PlatformState) : Registered.Public :=
  let regs := s.cpu.regs
  ⟨load.actualEntry, (regs.get? .x10).getD 0, (regs.get? .x11).getD 0,
    (regs.get? .x12).getD 0, (regs.get? .x13).getD 0, (regs.get? .x2).getD 0,
    continuation load, (word s ((regs.get? .x12).getD 0)).toNat⟩

structure Admitted (load : Load .linuxRV) (s : PlatformState) : Prop where
  entry : Entry (key load s) (guestMapping s) s.physical s.footprint s.cpu
  firstAligned : (key load s).a.toNat % 8 = 0
  secondAligned : (key load s).b.toNat % 8 = 0
  stackAligned : (key load s).stack.toNat % 16 = 0
  resumedOutside : ((key load s).resume - (key load s).entry).toNat ≥ 44
  linked : Linked .linuxRV load (view s)
    (fun p n => ∀ j, j < n → s.mapping.executable (address p j))
    (key load s).countPointer (key load s).output (key load s).stack
  protectedBacking : ∀ r ∈ code .linuxRV (key load s) :: dataReads .linuxRV (key load s),
    ∀ i, i < r.size → s.footprint (s.physical (address r.base i)).toNat
  placement : ∀ i, i < 8 → s.physical (address (key load s).output i) =
    address (s.physical (key load s).output) i
  outside : ∀ a, (∀ i, i < 8 → a ≠ address (key load s).output i) →
    ∀ i, i < 8 → (s.physical a).toNat ≠ (address (s.physical (key load s).output) i).toNat

def samePlatform (s t : PlatformState) : Prop :=
  t.mapping = s.mapping ∧ t.physical = s.physical ∧ t.footprint = s.footprint

def Observes (load : Load .linuxRV) (s : PlatformState) (trace : List Registered.Event) (out : PlatformState) : Prop :=
  Executes s.cpu trace out.cpu ∧ out.cpu.regs.get? .PC = some (continuation load) ∧
    samePlatform s out ∧ ∀ e ∈ trace, e.pc ≠ continuation load

def memoryFrame (load : Load .linuxRV) (s t : PlatformState) : Prop :=
  ∀ a, (∀ i, i < 8 → a ≠ address (key load s).output i) → view t a = view s a

def outputOnly (load : Load .linuxRV) (s t : PlatformState) : Prop :=
  let k := key load s
  t.cpu.regs.get? .x10 = some 0 ∧ t.cpu.regs.get? .x11 = some (address k.b k.count) ∧
  t.cpu.regs.get? .x12 = some 0 ∧ t.cpu.regs.get? .x14 = some 0 ∧
  t.cpu.regs.get? .x15 = some 0 ∧ t.cpu.regs.get? .x16 = some 0 ∧
  t.cpu.mem = (patchWord s.cpu (s.physical k.output) (reference (view s) k.a k.b k.count).2).mem

def continued (load : Load .linuxRV) (s t : PlatformState) : Prop :=
  let k := key load s
  t.cpu.regs.get? .PC = some k.resume ∧ t.cpu.regs.get? .nextPC = some k.resume ∧
  t.cpu.regs.get? .x2 = some k.stack ∧ sameRegisters s.cpu t.cpu ∧ sameAux s.cpu t.cpu ∧ samePlatform s t ∧
  ∃ call ∈ incoming .linuxRV, ∃ offset, offset ≥ 8 ∧
    load.actualCall + BitVec.ofInt 64 (-(Int.ofNat call.offset)) = load.actualEntry ∧
    k.resume = load.actualCall + BitVec.ofNat 64 call.call.length ∧
    decodeResume .linuxRV call.first call.second = some offset ∧
    word t (address k.stack offset) = word t k.output

def registered : Registered.Machine .linuxRV where
  State := PlatformState
  image := imageBytes.map UInt8.ofBitVec
  admitted := Admitted
  publicKey := key
  bytes := view
  interaction := fun events =>
    events.filterMap fun e => if 0 < e.fetch then none else some .os
  observed := Observes
  status := fun s => (s.cpu.regs.get? .x10).getD 1
  frame := memoryFrame
  returned := continued
  disclosure := outputOnly
  writtenWord := word
  leases := fun load s external => Leases .linuxRV (key load s) external
  bound := fun n => 9*n + 10

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.Equal.RISCV64
