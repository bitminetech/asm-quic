import Expected.QuicCrxTouchesBaseline
import Models.QuicCrxTouchesRISCV64Boundary

noncomputable section
namespace Quic.CrxTouches.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Equal)
open Quic.Put24.Contract (Load)
open Registered (Public Obs)

structure Invocation where
  state : RAMMachine
  mapping : LinuxMapping
  ranges : Address
  query : Address
  output : Address
  physical : Address
  projection : OutputProjection mapping state output physical

def key (load : Load .linuxRV) (c : Invocation) : Public :=
  ⟨c.ranges, c.query, c.output, (c.state.regs.get? .x2).getD 0,
    load.actualEntry, Registered.returnPC load⟩

def observe (s : RAMMachine) (pc : Address) (site width : Nat) : Obs :=
  let fetchWidth := if pc.toNat % 4 = 0 then 4 else width
  let a0 := (s.regs.get? .x10).getD 0
  let a1 := (s.regs.get? .x11).getD 0
  let a2 := (s.regs.get? .x12).getD 0
  ⟨⟨.fetch, pc, fetchWidth⟩, (match site with
    | 0 | 12 => [⟨.read, a0, 8⟩]
    | 2 => [⟨.read, a1, 8⟩]
    | 4 => [⟨.read, a1 + 8, 8⟩]
    | 16 => [⟨.read, a0 + 8, 8⟩]
    | 34 => [⟨.write, a2, 8⟩]
    | _ => []), []⟩

def transition (base : Address) (s : RAMMachine) (o : Obs) (t : RAMMachine) : Prop :=
  ∃ site ∈ sites, ∃ width ins,
    At base site s ∧ fetchDecode.run s = .ok (some (width, ins)) s ∧
    o = observe s (sitePC base site) site width ∧ retire.run s = .ok true t

structure Admitted (load : Load .linuxRV) (c : Invocation) : Prop where
  linked : Registered.Linked .linuxRV load c.mapping.byteAt
  text : ∀ i (hi : i < image.length),
    c.mapping.byteAt (sitePC load.actualEntry i) = image[i]
  pc : At load.actualEntry 0 c.state
  alignedEntry : load.actualEntry.toNat % 4 = 0
  inputs : Inputs c.state c.ranges c.query c.output
  continuation : c.state.regs.get? .x1 = some (Registered.returnPC load)
  returnAligned : Sail.BitVec.access (Registered.returnPC load) 0 = 0#1
  runtime : Runtime c.mapping load.actualEntry c.state
  readCount : ∀ s, SameEnvironment c.state s → LoadRAM c.mapping s c.ranges
  readQuery : ReadPair c.mapping c.state c.query
  readReceived : ReadWindow c.mapping c.state (c.ranges+8) 4
  writable : OutputRAM c.mapping load.actualEntry c.state c.output c.physical

def registered : Registered.Model .linuxRV where
  Invocation := Invocation
  State := RAMMachine
  image := image.map UInt8.ofBitVec
  key := key
  initial := Invocation.state
  admitted := Admitted
  step := fun load _ => transition load.actualEntry
  before := fun c => c.mapping.byteAt
  after := fun c t => c.projection.bytes t
  complete := fun load _ t => t.regs.get? .PC = some (Registered.returnPC load)
  abi := fun load c t => t.regs.get? .PC = some (Registered.returnPC load) ∧
    ∀ r, r ≠ .PC → r ≠ .nextPC → (∀ a : Arg, r ≠ a.reg) →
      t.regs.get? r = c.state.regs.get? r
  status := fun t => (t.regs.get? .x10).getD 0
  bound := 48

def LinuxExpected : Prop := Equal (Registered.requirements registered)

end Quic.CrxTouches.RISCV64
