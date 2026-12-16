import Proofs.QuicRefAckedRISCV64Prior
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l} {es : List StreamResetAcked.Registered.TraceEvent}

def markKey (a : Invocation) : Quic.Put24.Contract.Public :=
  let p := buffers a
  let v := flagsPtr p (answer a)
  ⟨childEntry p .reset,v,v,p.childSP .linuxRV,linkPC p .reset⟩

def markTrace (a : Invocation) := StreamResetAcked.Registered.trace .linuxRV (markKey a)

structure MarkEvidence (a : Invocation) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (linkPC (buffers a) .reset)
  keeps : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x5 → t.regs.get? r = s.regs.get? r
  physical : t.mem = (patch s (a.physical (flagsPtr (buffers a) (answer a))) 8 (newFlags a)).mem
  mem : bytes a t = written (bytes a s) (flagsPtr (buffers a) (answer a)) (newFlags a)

theorem MarkRun.evidence (run : MarkRun a (d.load .reset) s es t) (e : Loaded l a)
    (h : MarkStart a s) (slot : FlagSlot (buffers a) (answer a)) :
    MarkEvidence a s t ∧ es = markTrace a ∧ es.length ≤ 5 ∧
      StreamResetAcked.Registered.Footprint .linuxRV (markKey a) := by
  let p := buffers a
  have bound := bound_calls e d
  obtain ⟨c,call,map,entry,go⟩ := run
  let m := StreamResetAcked.RISCV64.registered
  have proof := StreamResetAcked.RISCV64.linux_equal
  have abi := proof.callingConvention.2 _ _ _ _ entry go
  have mem := (proof.referenceOutput _ _ _ _ entry go).1
  have trace := proof.publicControlAndAddresses.1 _ _ _ _ entry go
  have length := proof.terminationAndBounds.2 _ _ _ _ entry go
  have footprint := proof.memoryBounds _ _ _ _ entry go
  have sp : c.stack = frame p := by
    have sp := c.stackReg
    rw [call] at sp
    exact Option.some.inj (sp.symm.trans h.sp)
  have flags : c.p.flags = flagsPtr p (answer a) := by rw [call];exact h.ptr
  have key : m.publicKey (d.load .reset) (markState c s) = markKey a := by
    have child : (buffers a).childSP .linuxRV = frame p := BitVec.sub_zero _
    have ret : (d.load .reset).actualCall + 4 = linkPC (buffers a) .reset :=
      continuation_eq bound .reset
    change Quic.Put24.Contract.Public.mk (d.load .reset).actualEntry c.p.flags c.p.flags c.stack
      ((d.load .reset).actualCall + 4) = _
    dsimp only [markKey]
    rw [flags,sp,destination bound,ret,child]
  refine ⟨⟨abi.1.trans (congrArg some (continuation_eq bound .reset)),abi.2,?_,?_⟩,
    trace.trans (congrArg (StreamResetAcked.Registered.trace .linuxRV) key),?_,?_⟩
  · have phys : c.p.physical = a.physical (flagsPtr p (answer a)) := by
      rw [call];exact congrArg a.physical h.ptr
    change t.mem = (Quic.RISCV64.WordRAM.patchWord s c.p.physical
      (StreamResetAcked.mark (mappedBytes c.mapping c.p.flags 8))).mem at mem
    rw [map,flags,phys,h.prior e slot] at mem
    exact mem
  · have phys : c.p.physical = a.physical (flagsPtr p (answer a)) := by
      rw [call];exact congrArg a.physical h.ptr
    change t.mem = (Quic.RISCV64.WordRAM.patchWord s c.p.physical
      (StreamResetAcked.mark (mappedBytes c.mapping c.p.flags 8))).mem at mem
    rw [map,flags,phys,h.prior e slot] at mem
    exact (bytes_mem_congr (a := a) mem).trans (written_shift e slot s (newFlags a))
  · exact Nat.le_of_eq length
  · rw [← key]
    exact footprint

end Quic.RefAcked.RISCV64
