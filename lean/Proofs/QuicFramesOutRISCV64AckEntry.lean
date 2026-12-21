import Proofs.QuicFramesOutRISCV64AckRAM
import Proofs.QuicAckFrameRISCV64Equal

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

theorem AtAck.entry (h : AtAck a s) (e : Loaded l a) (z : AckImage a) :
    AckFrame.RISCV64.Loaded (a.calls (ackSite .linuxRV)) (ackGuest a z s) := by
  have g := e.geometry
  have geom := g.ackGeometry z.text (ackLocation a)
  have write {v : Address} {n : Nat} (ok : AckFrame.RISCV64.canWrite (ackArgs a) v n) :=
    ackWrite (a := a) g ok
  refine ⟨rfl,z.link,ackLocated e z,geom,h.pc,h.sp,h.link,h.spaceArg,h.request,h.state,
    h.out,h.present e,?_,z.aligned,?_,h.wrapper z,?_,
    fun u f => e.live u (h.lift z f),?_,
    fun v q n ok => e.writeInjective v q n (write ok),
    fun v n ok => e.writeLinear v n (write ok),
    fun _ _ ok _ hi => ackReserve e z ok hi,?_,
    fun u f v n ok => e.stores u (h.lift z f) v n (write ok),
    fun u f v ok => e.words u (h.lift z f) v (write ok),
    fun u f v ok => e.byteStores u (h.lift z f) v (write ok),
    fun u f => z.fetch u (h.lift z f)⟩
  · have link := h.linked e
    obtain ⟨entry,call,len,fit,out,wire,stk,_,image⟩ := link
    exact ⟨entry,call,len,fit,out,wire,stk,fun _ _ => trivial,image⟩
  · change Sail.BitVec.access (a.b.entry + 170) 0 = 0#1
    rw [e.located.entry]
    exact address_aligned e 170 (by decide)
  · intro v live
    rcases live with code|request
    · exact .inl (z.fixed _ code)
    · exact .inr ⟨v,request,rfl⟩
  · intro u kept
    exact e.translation u (fun j hj => (h.frame.regs j hj).trans (kept j hj))
  · intro u f v n ok
    have eq : mappedBytes (AckFrame.RISCV64.mapping (ackGuest a z s) u) v n =
        mappedBytes (mapping a u) v n := by
      rcases ok.1 with rfl|rfl|rfl|rfl <;> rfl
    rw [eq]
    rcases g.ackReads (r := a.b.entry+170) ok.2.2 with read|wire
    · exact e.reads u (h.lift z f) v n ⟨ok.1,ok.2.1,read⟩
    · exact z.wire u (h.lift z f) v n ok.1 ok.2.1 wire

end Quic.FramesOut.RISCV64
