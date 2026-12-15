import Expected.QuicTPIntBaseline
import Expected.QuicTPIntRISCV64Linked
import Expected.QuicTPIntRISCV64Path
import Expected.QuicTPIntRISCV64Trace

noncomputable section
namespace Quic.TPInt.RISCV64.RegisteredTarget
open Quic.TPInt.Registered
open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

open Quic.Vput.RISCV64 (Observation)
def body := bytes.map UInt8.ofBitVec
def width := Quic.Vlen.RISCV64.imageBytes.map UInt8.ofBitVec
def writer := Quic.Vput.RISCV64.imageBytes.map UInt8.ofBitVec ++ [1,0]

def physicalRead (s : RAMMachine) (phys : Address → Address) (v : Address) : BitVec 8 :=
  s.mem[(phys v).toNat]?.getD 0

structure Call where
  s : RAMMachine
  load : Load .linuxRV
  lease : Lease
  plan : CallPlan
  phys : Address → Address
  grant : CallGrant s load.base plan
  target : plan.target = load.ret
  away : Away load.base plan.target
  rights : Geometry load lease plan.originalSP plan.idPointer plan.input.valuePointer
    plan.capacityPointer plan.input.output body width writer
  code : Binding load body width writer (physicalRead s phys) lease.executable
  mapped : ∀ v, lease.executable v → (s.mem[(phys v).toNat]?).isSome = true
  unique : ∀ x y, lease.exclusive x →
    (lease.readable y ∨ lease.executable y ∨ lease.exclusive y) → phys x = phys y → x = y
  stack : ∀ i < 192, plan.physicalStack i = phys (plan.input.frame+BitVec.ofNat 64 i)
  widthSlot : ∀ i < 8, plan.width.physical+BitVec.ofNat 64 i = plan.physicalStack (136 + i)
  writerSlot : ∀ k, ∀ i < 16, (plan.stage k).leaf.physical+BitVec.ofNat 64 i =
    plan.physicalStack (160 + i)
  saved : ∀ k < 13, ∀ i < 8, plan.savedPhysical k+BitVec.ofNat 64 i = plan.physicalStack (8*k + i)
  header : ∀ i < 8, plan.finish.header+BitVec.ofNat 64 i = phys (plan.input.output+BitVec.ofNat 64 i)
  payload : ∀ i < 24, plan.finish.payload.physical i = phys (plan.input.output+8+BitVec.ofNat 64 i)
  padding : ∀ k, (plan.stage k).leaf.upper = 1

def inputs (a : Call) : Inputs :=
  ⟨a.plan.input.id,a.plan.input.value,a.plan.input.capacity,a.grant.validID,a.grant.validValue⟩

abbrev Events := List Observation × Option (List Address × List Address) ×
  List Observation × List Observation × List Observation × List Observation

def model : Model .linuxRV where
  image := body
  linked := LinuxLinkedExpected
  Call := Call
  State := RAMMachine
  Trace := Nat × Events
  cfg := inputs
  start := Call.s
  step := fun a => advance a.load.base a.plan
  stop := fun a u => u.regs.get? .PC = some a.plan.target
  abi := fun a t => t.regs.get? .PC = some a.plan.target ∧ t.regs.get? .x2 = some a.plan.originalSP ∧
    ∀ i : Fin 13, t.regs.get? (restoreRegister i) = a.s.regs.get? (restoreRegister i)
  status := fun t => t.regs.get? .x10
  unchanged := fun a t => ∀ q, ¬ onStack a.plan q → t.mem[q]? = a.s.mem[q]?
  published := fun a t wire =>
    (∀ i < 8, t.mem[(a.plan.finish.header + BitVec.ofNat 64 i).toNat]? =
      some ((BitVec.ofNat 64 wire.length >>> (8 * i)).setWidth 8)) ∧
    (∀ i (hi : i < wire.length), t.mem[(a.plan.finish.payload.physical i).toNat]? = some wire[i].toBitVec) ∧
    (∀ q, ¬ onStack a.plan q →
      (∀ i < 8, q ≠ (a.plan.finish.header + BitVec.ofNat 64 i).toNat) →
      (∀ i < wire.length, q ≠ (a.plan.finish.payload.physical i).toNat) → t.mem[q]? = a.s.mem[q]?)
  checked := fun a t o =>
    Observed a.s a.load.base a.plan ∧ CallEntry a.s a.load.base a.plan ∧
    BlockAt a.plan (stageDone a.load.base 2 (a.plan.stage 2)) 0 a.plan.finish.payload.wire ∧
    t = finishDone (stageDone a.load.base 2 (a.plan.stage 2)) a.load.base a.plan.finish ∧
    o = (callFuel a.plan,trace a.load.base a.plan)
  count := Prod.fst
  samePublic := fun a b => a.load.base = b.load.base ∧ PublicEquivalent a.plan b.plan

def expected := requirements model

def LinuxBaseline : Prop := Quic.Baseline.Equal expected

end Quic.TPInt.RISCV64.RegisteredTarget
