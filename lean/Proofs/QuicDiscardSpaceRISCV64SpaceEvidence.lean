import Proofs.QuicRecordGoneSpaceValue
import Proofs.QuicDiscardSpaceRISCV64SpaceChild
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

variable {d : Children l} {es : List Space.Registered.TraceEvent}

def spaceResult (a : Invocation) := BitVec.ofNat 64 (DropSpaceRecords.spaceOffset (space a).toNat)

def pnKey (a : Invocation) : Space.Registered.Public :=
  let p := buffers a
  ⟨childEntry p .space,p.selector,p.arg .linuxRV,p.childSP .linuxRV,
    linkPC p .space⟩

def pnTrace (a : Invocation) := Space.Registered.trace .linuxRV (pnKey a)

structure SpaceEvidence (a : Invocation) (s t : RAMMachine) : Prop where
  success : HasWord t 10 0
  pc : t.regs.get? .PC = some (linkPC (buffers a) .space)
  keeps : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x12 → t.regs.get? r = s.regs.get? r
  scratch12 : (t.regs.get? .x12).isSome
  mem : t.mem = (patch s (a.physical ((buffers a).arg .linuxRV)) 8 (spaceResult a)).mem

theorem SpaceRun.evidence (run : SpaceRun a (d.load .space) s es t) (e : Loaded l a)
    (h : SpaceStart a s) :
    SpaceEvidence a s t ∧ es = pnTrace a ∧ es.length ≤ 7 ∧
      Space.Registered.Footprint .linuxRV (pnKey a) := by
  let p := buffers a
  have bound := bound_calls e d
  obtain ⟨c,call,map,entry,go⟩ := run
  have cf : c.p = spaceCall a s := call.trans (spaceCall_eq e d s).symm
  let m := Space.RISCV64.registered
  have proof := Space.RISCV64.linux_equal
  have abi := proof.callingConvention.2 _ _ _ _ entry go
  have mem := (proof.referenceOutput _ _ _ _ entry go).1
  have trace := proof.publicControlAndAddresses.1 _ _ _ _ entry go
  have footprint := proof.memoryBounds _ _ _ _ entry go
  have sp : c.stack = frame p := by
    have sp := c.stackReg
    rw [cf] at sp
    exact Option.some.inj (sp.symm.trans h.sp)
  have publicKey : m.publicKey (d.load .space) (pnState c s) = pnKey a := by
    have child : p.childSP .linuxRV = frame p := BitVec.sub_zero _
    change Space.Registered.Public.mk _ c.p.input c.p.output c.stack _ = _
    rw [cf,sp,destination bound]
    have ret : (d.load .space).actualCall + 4 = linkPC (buffers a) .space :=
      continuation_eq bound .space
    rw [ret]
    dsimp only [pnKey]
    rw [show (buffers a).childSP .linuxRV = _ from child]
    rfl
  have success : HasWord t 10 0 := proof.referenceStatus _ _ _ _ entry go
  refine ⟨⟨success,?_,abi.2,?_,?_⟩,?_,?_,?_⟩
  · exact abi.1.trans (congrArg some (continuation_eq bound .space))
  · have valid : Space.Registered.validIndex c.p.index := by
      rw [c.index];exact entry.index
    have seven := (Space.RISCV64.retirement_prefixes c valid).2.2.2.2.2.2
    have origin : c.p.entry = s := by rw [cf];rfl
    rw [origin] at seven
    have same : t = Space.RISCV64.call7 c.p := spaceRaw_unique go.2.1 seven
    rw [same]
    let q := c.p
    change ((Space.RISCV64.call7 q).regs.get? .x12).isSome = true
    unfold Space.RISCV64.call7 Space.RISCV64.call6 Space.RISCV64.advance
    simp only [read_put_other _ _ _ _ (by decide : Register.x12 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC),
      read_put_other _ _ _ _ (by decide : Register.x12 ≠ .x10)]
    unfold Space.RISCV64.call5
    rw [read_put_other _ _ _ _ (by decide : Register.x12 ≠ .PC)]
    change ((put (Space.RISCV64.call4 q) .nextPC (q.pc + 16)).regs.get? .x12).isSome = true
    unfold Space.RISCV64.call4 Space.RISCV64.advance
    rw [read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC),
      read_put_other _ _ _ _ (by decide : Register.x12 ≠ .PC),read_put]
    rfl
  · change t.mem = (Quic.RISCV64.WordRAM.patchWord s c.p.physical (Space.Registered.result (mappedBytes c.mapping c.p.input 8))).mem at mem
    rw [cf,map] at mem
    change t.mem = (Quic.RISCV64.WordRAM.patchWord s _ (Space.Registered.result
      (mappedBytes (mapping a s) ((buffers a).selector) 8))).mem at mem
    rw [h.index e,Quic.RecordGone.Registered.space_value] at mem
    exact mem
  · exact trace.trans (congrArg (Space.Registered.trace .linuxRV) publicKey)
  · rw [trace];exact Nat.le_refl _
  · rw [← publicKey]
    exact footprint

end Quic.DiscardSpace.Machine.RISCV64
