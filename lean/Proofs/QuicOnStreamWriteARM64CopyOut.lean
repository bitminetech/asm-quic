import Proofs.QuicOnStreamWriteARM64CopyExec
import Proofs.QuicOnStreamWriteCopyMemory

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

def copyArena (a : Invocation os) := placed a.b (original a) a.x.copied

theorem CopyDone.control (e : Loaded load a) (k : CopyReady a s) (room : Space a.x)
    (more : 0 < a.x.count) (h : CopyDone a s t) :
    Control a (copyArena a) t ∧ Active a t ∧ reg t 21 = BitVec.ofNat 64 a.x.chunk ∧
    t.pc = (buffers a).entry + BitVec.ofNat 64 192 := by
  have grant := e.geometry.copyGrant e.input room more
  have changeBytes : Moved a.b a.x (bytes s.mem) (bytes t.mem) :=
    moved os.profile (Quic.StreamAdvance.ARM64.bytes_address _) (Quic.StreamAdvance.ARM64.bytes_address _) h.memory
  obtain ⟨view,same⟩ := changeBytes.result e.geometry e.input k.held.view grant
  have spill : Spill (saveBase a.b) (saved a) (bytes t.mem) :=
    fun j hj => (same _ (save_cell e j hj).read).trans (k.held.spill j hj)
  obtain ⟨raw,⟨_,_,pc⟩,_,rest⟩ := h.witness
  have ret := copy_ret e
  rw [← ret] at pc
  obtain ⟨perm,read⟩ := Quic.Copy.ARM64.access_preserved rest.1 rest.2
  have vectors : t.vregs = s.vregs := by
    have eq := congrArg State.vregs h.frame.2
    exact eq
  have thread : t.tpidrEl0 = s.tpidrEl0 := by
    have eq := congrArg State.tpidrEl0 h.frame.2
    exact eq
  have fpsr : t.fpsr = s.fpsr := by
    have eq := congrArg State.fpsr h.frame.2
    exact eq
  have sp : t.sp = s.sp := by
    have eq := congrArg State.sp h.frame.2
    exact eq
  have frame : Framed a t := by
    apply k.held.frame.extend
    refine ⟨?_,perm,read⟩
    intro v away
    have no : ¬ Copy.Inside (payload a).dst (payload a).count v := by
      simp only [payload,Buffers.copyBuffers]
      exact fun hit => away (.inl (inside_hit grant.target hit))
    exact (h.memory v).trans (if_neg no)
  refine ⟨?_,?_,?_,by cases os <;> exact pc⟩
  · exact ⟨frame,view,spill,h.live,vectors.trans k.held.vector,
      thread.trans k.held.thread,fpsr.trans k.held.fpsr,
      ⟨(h.frame.1 18 (by decide) (by decide) (by decide) (by decide)).trans k.held.reserved.1,
        (h.frame.1 25 (by decide) (by decide) (by decide) (by decide)).trans k.held.reserved.2.1,
        (h.frame.1 26 (by decide) (by decide) (by decide) (by decide)).trans k.held.reserved.2.2.1,
        (h.frame.1 27 (by decide) (by decide) (by decide) (by decide)).trans k.held.reserved.2.2.2.1,
        (h.frame.1 28 (by decide) (by decide) (by decide) (by decide)).trans k.held.reserved.2.2.2.2.1,
        (h.frame.1 31 (by decide) (by decide) (by decide) (by decide)).trans k.held.reserved.2.2.2.2.2⟩,
      sp.trans k.held.sp,(h.frame.1 19 (by decide) (by decide) (by decide) (by decide)).trans k.held.state,
      (h.frame.1 23 (by decide) (by decide) (by decide) (by decide)).trans k.held.event⟩
  · exact ⟨(h.frame.1 20 (by decide) (by decide) (by decide) (by decide)).trans k.active.ptr,
      (h.frame.1 24 (by decide) (by decide) (by decide) (by decide)).trans k.active.count⟩
  · exact (h.frame.1 21 (by decide) (by decide) (by decide) (by decide)).trans k.offset

end Quic.OnStreamWrite.ARM64
