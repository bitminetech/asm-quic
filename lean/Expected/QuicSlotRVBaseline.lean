import Expected.QuicSlotBaseline
import Expected.QuicSlotRVIntegration
import Expected.QuicSlotRVAudit

noncomputable section
namespace Quic.Slot.RISCV64

open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline
open Quic.Put24.Contract (Profile Load Fits)
open Quic.Slot.Registered

structure Call where
  mapping : LinuxMapping
  initial : RAMMachine
  args : Arguments
  sp : Word
  footprint : Nat → Prop
  scope : Scope

def ByteEffects (s : Call) (t : RAMMachine) : Prop :=
  (∀ i, i < 8 → t.mem[(s.args.physical + BitVec.ofNat 64 i).toNat]? =
    some (((desired s.mapping s.args) >>> (8 * i)).setWidth 8)) ∧
  (∀ address, (∀ i, i < 8 → address ≠ (s.args.physical + BitVec.ofNat 64 i).toNat) →
    t.mem[address]? = s.initial.mem[address]?)

def ReturnEffects (s : Call) (t : RAMMachine) : Prop :=
  (retirePath s.args.base (executionPath s.mapping s.args)).run s.initial = .ok true t ∧
  Audited s.mapping s.args s.initial (executionPath s.mapping s.args) t ∧
  t.mem = (patchWord s.initial s.args.physical (desired s.mapping s.args)).mem ∧
  t.regs.get? .x10 = some 0 ∧ t.regs.get? .PC = some s.args.target ∧
  ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x5 → reg ≠ .x10 →
    reg ≠ .x13 → reg ≠ .x16 → reg ≠ .x17 → t.regs.get? reg = s.initial.regs.get? reg

def DataRegions (s : Call) (size : Nat) (trace : List Observation) : Prop :=
  (∀ pc input output, (pc, input, output) ∈ trace →
    ∀ address width, input = some (address, width) →
    (address ∈ [s.args.handlePtr, s.args.countPtr, s.args.stridePtr, s.args.tablePtr] ∧ width = 8) ∨
    (InRange s.mapping s.args ∧ width = 4 ∧ Fits ⟨s.args.state, size⟩ ⟨.read, address, width⟩)) ∧
  (∀ pc input output, (pc, input, output) ∈ trace →
    ∀ address width, output = some (address, width) → address = s.args.output ∧ width = 8)

def expectedTrace (s : Call) : List Observation :=
  (executionPath s.mapping s.args).map (event s.mapping s.args)

def ptrs (s : Call) : Pointers :=
  ⟨s.args.state, s.args.tablePtr, s.args.countPtr,
   s.args.stridePtr, s.args.handlePtr, s.args.output, s.sp⟩

def values (s : Call) : Inputs :=
  ⟨table s.mapping s.args, count s.mapping s.args, stride s.mapping s.args, handle s.mapping s.args, project s.mapping s.args⟩

structure Ready (l : Load .linuxRV) (k : TableKind) (s : Call) : Prop where
  entry : Context s.mapping s.initial s.args s.footprint s.scope
  base : s.args.base = l.actualEntry
  aligned : s.args.base.toNat % 4 = 0
  sp : s.initial.regs.get? .x2 = some s.sp
  target : s.args.target = l.actualCall + 4
  linked : LinkedCall .linuxRV l s.mapping.byteAt
    (fun base n => ∀ i, i < n → s.mapping.executable (base + BitVec.ofNat 64 i))
    k s.args.state s.sp s.args.tablePtr s.args.countPtr s.args.stridePtr s.args.handlePtr s.args.output

def registered : Machine .linuxRV where
  Input := Call
  State := RAMMachine
  ptr := ptrs
  values := values
  ready := Ready
  runs := fun _ s trace t => Complete s.mapping s.initial s.args t ∧ trace = expectedTrace s
  status := fun t => t.regs.get? .x10
  bytes := ByteEffects
  returned := ReturnEffects
  regions := DataRegions
  integration := CallerExpected

def LinuxExpected : Prop := Equal (Registered.requirements registered)

end Quic.Slot.RISCV64
