import Proofs.QuicRefLostRISCV64Child
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l} {es : List RefStream.Registered.TraceEvent}

def answer (a : Invocation) := RefAcked.lookup (arena a a.initial) (input a).toNat

def lookupKey (a : Invocation) : RefStream.Registered.Public :=
  let p := buffers a
  ⟨childEntry p .find,p.state,p.request,p.arg .linuxRV,p.childSP .linuxRV,
    linkPC p .find,input a,a.input.key.slotOffset,a.input.key.path⟩

def lookupTrace (a : Invocation) := RefStream.Registered.trace .linuxRV (lookupKey a)

structure FindEvidence (a : Invocation) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (linkPC (buffers a) .find)
  keeps : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 →
    r ≠ .x10 → r ≠ .x11 → t.regs.get? r = s.regs.get? r
  mem : t.mem = (patch s (a.physical ((buffers a).arg .linuxRV)) 8 (answer a)).mem

theorem FindRun.evidence (run : FindRun a (d.load .find) s es t) (e : Loaded l a)
    (h : FindStart a s) :
    FindEvidence a s t ∧ es = lookupTrace a ∧ es.length ≤ 21 ∧
      RefStream.Registered.Footprint .linuxRV (lookupKey a) (buffers a).extent := by
  let p := buffers a
  have bound := bound_calls e d
  have key := h.matchesKey e
  obtain ⟨c,call,map,entry,go⟩ := run
  have cf : c.p = findCall a s := call.trans (findCall_eq e d s).symm
  have cx : c.input = RefStream.RISCV64.inputFrom (findCall a s) (mapping a s) := by
    rw [RefStream.RISCV64.Context.input,cf,map]
  let m := RefStream.RISCV64.registered
  have proof := RefStream.RISCV64.linux_equal
  have abi := proof.callingConvention.2 _ _ _ _ entry go
  have mem := (proof.referenceOutput _ _ _ _ entry go).1
  have trace := proof.publicControlAndAddresses.1 _ _ _ _ entry go
  have length := (proof.terminationAndBounds.2 _ _ _ _ entry go).1
  have footprint := proof.memoryBounds _ _ _ _ entry go
  have sp : c.stack = frame p := by
    have sp := c.stackReg
    rw [cf] at sp
    exact Option.some.inj (sp.symm.trans h.sp)
  have publicKey : m.publicKey (d.load .find) (lookupState c s) = lookupKey a := by
    have child : p.childSP .linuxRV = frame p := BitVec.sub_zero _
    change RefStream.Registered.Public.mk _ c.p.state c.p.refWord c.p.output c.stack _
      c.input.refOffset c.input.slotOffset c.input.path = _
    rw [cx,key.offset,key.slot,key.path,cf,sp,destination bound]
    have ret : (d.load .find).actualCall + 4 = linkPC (buffers a) .find :=
      continuation_eq bound .find
    rw [ret]
    dsimp only [lookupKey]
    rw [show (buffers a).childSP .linuxRV = _ from child]
    rfl
  have extent : m.stateSize (lookupState c s) = p.extent := by
    change c.p.stateSize = _
    rw [cf];rfl
  refine ⟨⟨?_,abi.2,?_⟩,?_,length,?_⟩
  · exact abi.1.trans (congrArg some (continuation_eq bound .find))
  · change t.mem = (Quic.RISCV64.WordRAM.patchWord s c.p.physical c.input.word).mem at mem
    rw [cx,key.word,cf] at mem
    exact mem
  · exact trace.trans (congrArg (RefStream.Registered.trace .linuxRV) publicKey)
  · rw [← publicKey,← extent]
    exact footprint

end Quic.RefLost.RISCV64
