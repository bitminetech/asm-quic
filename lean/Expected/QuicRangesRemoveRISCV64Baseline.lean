import Models.RISCV64Resident
import Expected.QuicRangesRemoveBaseline
import Expected.QuicRangesRemoveRISCV64Bytes
import Expected.QuicRangesRemoveRISCV64Trace

noncomputable section
namespace Quic.RangesRemove.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RangesRemove.Registered Quic.Baseline
open Quic.Put24.Contract (Load)

structure Invocation where
  context : RunContext
  inputs : ScalarInputs

def stack (a : Invocation) : BitVec 64 := (a.context.initial.regs.get? .x2).getD 0

structure LoadedEntry (load : Load .linuxRV) (a : Invocation) : Prop where
  core : CallEntry a.context a.inputs
  linked : Linked .linuxRV load
    (fun address => (a.context.initial.mem[(a.context.physical address).toNat]?).getD 0)
    ⟨a.context.space, (listSize (capacity a.context).toNat)⟩
  base : a.context.base = load.actualEntry
  continuation : a.inputs.link = returnPC load
  extent : LinearState a.context
  indexExtent : (Region.mk a.context.indexPtr 16).Valid
  leases : (Region.mk a.context.space (listSize (capacity a.context).toNat)).Disjoint ⟨a.context.indexPtr, 16⟩
  indexPhysical : ∀ k, k < 16 →
    a.context.footprint (a.context.physical (a.context.indexPtr + BitVec.ofNat 64 k)).toNat
  incomingPhysical : ∀ caller, load.displacement = BitVec.ofInt 64 (site .linuxRV caller).displacement →
    ∀ k, k < ((site .linuxRV caller).call ++ (site .linuxRV caller).continuation).length →
    a.context.footprint (a.context.physical (load.actualCall + BitVec.ofNat 64 k)).toNat
  alignedStack : (stack a).toNat % 16 = 0

def ordinary (base : BitVec 64) : List (BitVec 64) :=
  sites.map fun off => base + BitVec.ofNat 64 off

def registered : Model .linuxRV where
  Initial := Invocation
  Final := RAMMachine
  Event := Event
  image := imageBytes.map UInt8.ofBitVec
  entry := LoadedEntry
  run := fun _ a events t => Traced a.context events a.context.initial t
  publicKey := fun load a => ⟨load.actualEntry, a.context.space, a.context.indexPtr, stack a,
    returnPC load, (count a.context).toNat, (index a.context).toNat, (capacity a.context).toNat⟩
  trace := fun _ a => callTrace a.context
  inputBytes := fun a => bytes a.context.initial
  outputBytes := bytes
  stateAddress := fun a => physicalSpace a.context
  statusWord := fun t => (t.regs.get? .x10).getD 0
  returned := fun load a t =>
    t.regs.get? .PC = some (returnPC load) ∧ t.regs.get? .x1 = some (returnPC load) ∧
      ResidentFrame a.context.footprint a.context.initial t
  data := fun e => e.data.map (fun
    | .read addr width => Data.read addr width
    | .write addr width => Data.write addr width)
  stackRead := false
  stepBound := 62
  externalActions := fun load => actions (ordinary load.actualEntry) Event.pc

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.RangesRemove.RISCV64
