import Proofs.QuicOnStreamWriteX86Allocate
import Proofs.QuicOnStreamWritePlacement

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def allocatedArena (a : Invocation os) :=
  placed a.b (original a) (a.x.allocation.after a.x.arena)

theorem Allocated.control (e : Loaded load a) (k : AllocReady a s) (h : Allocated a s t)
    (nz : a.x.offset ≠ 0) :
    Control a (allocatedArena a) t ∧ Active a t ∧
    wordAt (bytes t.mem) (a.b.locator os.profile) = a.x.offset ∧
    wordAt (bytes t.mem) (a.b.output os.profile) = BitVec.ofNat 64 a.x.chunk ∧
    t.rip = (buffers a).entry + BitVec.ofNat 64 159 := by
  have mem : AfterAllocation os.profile a.b (bytes s.mem) (bytes t.mem) := h.memory
  obtain ⟨view,amt⟩ := mem.result e.geometry e.input k.held.view nz k.amount
  have pos := e.geometry.output.2.1
  have sz : Geometry.outputAt os.profile = 24 := by cases os <;> rfl
  have spill : Spill (saveBase a.b) (saved a) (bytes t.mem) := by
    intro j hj
    have savedPos := saved_position e j hj
    have cell := save_cell e j hj
    change j < 4 at hj
    exact (mem.stack e.geometry cell.read (by unfold buffers at *; omega)).trans (k.held.spill j hj)
  have slot : wordAt (bytes t.mem) (a.b.locator os.profile) = a.x.offset := by
    have idx := e.geometry.locator.2.1
    have atSlot : locatorAt os.profile = 8 := by cases os <;> rfl
    exact (mem.stack e.geometry (Geometry.inStack e.geometry.locator.1) (by omega)).trans k.slot
  have frame : Framed a t := by
    apply k.held.frame.extend
    intro v hv
    have eq := mem.outside e.geometry (v := v) ⟨fun hit => hv (.inl hit),fun hit => hv (.inr hit)⟩
    change Quic.StreamAdvance.X86_64.bytes t.mem v.toNat = Quic.StreamAdvance.X86_64.bytes s.mem v.toNat at eq
    rw [Quic.StreamAdvance.X86_64.bytes_address,Quic.StreamAdvance.X86_64.bytes_address] at eq
    exact congrArg UInt8.toBitVec eq
  have event : wordAt (bytes t.mem) (frameBase a.b) = a.b.event := by
    obtain ⟨cell,off⟩ := temp_position e (d := 0) (by decide) (by decide)
    have eq := mem.stack e.geometry cell.read (by omega)
    rw [localAt,show frameBase a.b + BitVec.ofNat 64 0 = frameBase a.b by bv_omega] at eq
    exact eq.trans k.held.event
  refine ⟨?_,?_,slot,amt,?_⟩
  · exact ⟨frame,view,spill,h.live,h.ambient.trans k.held.ambient,
      ⟨(h.regs .r14 (by simp [HeapAlloc.X86_64.preserved])).trans k.held.reserved.1,
        (h.regs .r15 (by simp [HeapAlloc.X86_64.preserved])).trans k.held.reserved.2⟩,
      by rw [h.sp,k.sp]; unfold buffers; bv_omega,(h.regs .r13 (by simp [HeapAlloc.X86_64.preserved])).trans k.held.state,
      event⟩
  · exact ⟨(h.regs .rbp (by simp [HeapAlloc.X86_64.preserved])).trans k.active.ptr,
      (h.regs .rbx (by simp [HeapAlloc.X86_64.preserved])).trans k.active.count⟩
  · obtain ⟨d,_,_,_,_,pc⟩ := h.witness
    have ret := (return_sites e.link e.located e.incoming.1).2.1
    rw [← ret] at pc
    cases os <;> exact pc

end Quic.OnStreamWrite.X86_64
