import Proofs.QuicOnStreamWriteX86CopyExec
import Proofs.QuicOnStreamWriteCopyMemory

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

def copyArena (a : Invocation os) := placed a.b (original a) a.x.copied

theorem CopyDone.control (e : Loaded load a) (k : CopyReady a s) (room : Space a.x)
    (more : 0 < a.x.count) (h : CopyDone a s t) :
    Control a (copyArena a) t ∧ Active a t ∧ t.regs.r12 = BitVec.ofNat 64 a.x.chunk ∧
    t.rip = (buffers a).entry + BitVec.ofNat 64 215 := by
  have grant := e.geometry.copyGrant e.input room more
  have changeBytes : Moved a.b a.x (bytes s.mem) (bytes t.mem) :=
    moved os.profile (Quic.StreamAdvance.X86_64.bytes_address _) (Quic.StreamAdvance.X86_64.bytes_address _) h.memory
  obtain ⟨view,same⟩ := changeBytes.result e.geometry e.input k.held.view grant
  have spill : Spill (saveBase a.b) (saved a) (bytes t.mem) :=
    fun j hj => (same _ (save_cell e j hj).read).trans (k.held.spill j hj)
  obtain ⟨raw,⟨_,_,pc⟩,_,rest⟩ := h.witness
  have ret := copy_ret e
  rw [← ret] at pc
  have cell := (temp_position e (d := 0) (by decide) (by decide)).1.read
  rw [localAt,show frameBase a.b + BitVec.ofNat 64 0 = frameBase a.b by bv_omega] at cell
  have event := (same _ cell).trans k.held.event
  have frame : Framed a t := by
    apply k.held.frame.extend
    intro v away
    have no : ¬ Copy.Inside (payload a).dst (payload a).count v := by
      simp only [payload,Buffers.copyBuffers]
      exact fun hit => away (.inl (inside_hit grant.target hit))
    exact (h.memory v).trans (if_neg no)
  refine ⟨?_,?_,?_,by cases os <;> exact pc⟩
  · exact ⟨frame,view,spill,h.live,h.ambient.trans k.held.ambient,
      ⟨(h.regs .r14 (by simp [HeapAlloc.X86_64.preserved])).trans k.held.reserved.1,
        (h.regs .r15 (by simp [HeapAlloc.X86_64.preserved])).trans k.held.reserved.2⟩,
      by rw [h.sp,k.sp]; unfold buffers; bv_omega,(h.regs .r13 (by simp [HeapAlloc.X86_64.preserved])).trans k.held.state,
      event⟩
  · exact ⟨(h.regs .rbp (by simp [HeapAlloc.X86_64.preserved])).trans k.active.ptr,
      (h.regs .rbx (by simp [HeapAlloc.X86_64.preserved])).trans k.active.count⟩
  · exact (h.regs .r12 (by simp [HeapAlloc.X86_64.preserved])).trans k.offset

end Quic.OnStreamWrite.X86_64
