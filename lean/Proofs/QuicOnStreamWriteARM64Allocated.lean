import Proofs.QuicOnStreamWriteARM64Allocate
import Proofs.QuicOnStreamWritePlacement

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def allocatedArena (a : Invocation os) :=
  placed a.b (original a) (a.x.allocation.after a.x.arena)

theorem Allocated.control (e : Loaded load a) (k : AllocReady a s) (h : Allocated a s t)
    (nz : a.x.offset ≠ 0) :
    Control a (allocatedArena a) t ∧ Active a t ∧
    wordAt (bytes t.mem) (a.b.locator os.profile) = a.x.offset ∧
    wordAt (bytes t.mem) (a.b.output os.profile) = BitVec.ofNat 64 a.x.chunk ∧
    t.pc = (buffers a).entry + BitVec.ofNat 64 148 := by
  have mem : AfterAllocation os.profile a.b (bytes s.mem) (bytes t.mem) := h.memory
  obtain ⟨view,amt⟩ := mem.result e.geometry e.input k.held.view nz k.amount
  have pos := e.geometry.output.2.1
  have sz : Geometry.outputAt os.profile = 88 := by cases os <;> rfl
  have spill : Spill (saveBase a.b) (saved a) (bytes t.mem) := by
    intro j hj
    have savedPos := saved_position e j hj
    have cell := save_cell e j hj
    change j < 8 at hj
    exact (mem.stack e.geometry cell.read (by unfold buffers at *; omega)).trans (k.held.spill j hj)
  have slot : wordAt (bytes t.mem) (a.b.locator os.profile) = a.x.offset := by
    have idx := e.geometry.locator.2.1
    have atSlot : locatorAt os.profile = 64 := by cases os <;> rfl
    exact (mem.stack e.geometry (Geometry.inStack e.geometry.locator.1) (by omega)).trans k.slot
  have frame : Framed a t := by
    exact k.held.frame.extend ⟨fun v hv => h.frame.outside v
      (fun bad => hv (bad.imp id (submem e.geometry.output.1))),h.frame.perm,h.frame.readable⟩
  refine ⟨?_,?_,slot,amt,?_⟩
  · exact ⟨frame,view,spill,h.live.trans k.held.live,h.vectors.trans k.held.vector,
      (congrArg Prod.fst h.system).trans k.held.thread,(congrArg Prod.snd h.system).trans k.held.fpsr,
      ⟨(h.registers 18 (by decide)).trans k.held.reserved.1,
        (h.registers 25 (by decide)).trans k.held.reserved.2.1,
        (h.registers 26 (by decide)).trans k.held.reserved.2.2.1,
        (h.registers 27 (by decide)).trans k.held.reserved.2.2.2.1,
        (h.registers 28 (by decide)).trans k.held.reserved.2.2.2.2.1,
        (h.registers 31 (by decide)).trans k.held.reserved.2.2.2.2.2⟩,
      h.sp.trans k.held.sp,(h.registers 19 (by decide)).trans k.held.state,
      (h.registers 23 (by decide)).trans k.held.event⟩
  · exact ⟨(h.registers 20 (by decide)).trans k.active.ptr,
      (h.registers 24 (by decide)).trans k.active.count⟩
  · obtain ⟨d,_,_,_,_,pc⟩ := h.witness
    have ret := (return_sites e.link e.located e.incoming.1).2.1
    rw [← ret] at pc
    cases os <;> exact pc

end Quic.OnStreamWrite.ARM64
