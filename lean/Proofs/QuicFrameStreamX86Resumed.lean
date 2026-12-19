import Proofs.QuicFrameStreamX86Child


namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes}

structure Resumed (a : Invocation os) (x : Header) (s : Cpu) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 231
  status : s.regs.rax = 0
  output : s.regs.r12 = a.b.output
  next : wordAt (bytes s.mem) (frameBase a.b) = BitVec.ofNat 64 x.next

theorem resumed (e : Loaded load a) {x : Header} (o : Owned a.input) (k : Looking a x s)
    (d : Quic.OnStreamFrame.X86_64.Done 0 (nested e o k) m t) : Resumed a x t := by
  have h : AfterCall os.profile a.b (bytes s.mem) (bytes t.mem) := d.frame.outside
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    intro j hj
    apply Eq.trans _ (k.spill j hj)
    apply h.word e.geometry (save_cell e j hj)
    rw [save_address e j hj]
    have above : (saveBase (buffers a)).toNat = (frameBase (buffers a)).toNat + 88 := by
      have := e.geometry.fp_nat
      have lo := e.geometry.below
      have size : Registered.frame os.profile = 120 := by cases os <;> rfl
      unfold writable at lo
      unfold saveBase
      rw [frame_eq _ os]
      simp only [buffers, BitVec.toNat_add, show (88 : Address).toNat = 88 by rfl]
      omega
    rw [above,frame_eq _ os]
    unfold buffers
    omega
  have abi := d.abi
  have link : a.b.inner.ret = (buffers a).entry + BitVec.ofNat 64 231 := by
    rw [e.geometry.receiverReturn]
    cases os <;> rfl
  have frame : Framed a t := by
    apply k.frame.extend
    have f := d.frame

    intro v away
    apply f v
    exact fun bad => away (bad.imp id (fun q => q.imp id (fun hit => submem e.geometry.innerScratch hit)))
  have stack : s.regs.rsp + 8 = frameBase (buffers a) := by
    rw [k.sp,Buffers.childSP,← frame_eq a.b os]
    cases os <;> exact BitVec.sub_add_cancel _ _
  have keep := abi.2.2.2.1
  refine ⟨⟨frame,fun _ _ => rfl,spill,abi.2.2.1,abi.2.2.2.2.trans k.ambient,
    (keep .r14 (by simp [HeapFree.X86_64.preserved])).trans k.r14,
    (keep .r15 (by simp [HeapFree.X86_64.preserved])).trans k.r15,abi.2.1.trans stack⟩,
    d.pc.trans link,d.status,(keep .r12 (by simp [HeapFree.X86_64.preserved])).trans k.output,?_⟩
  apply Eq.trans _ k.next
  apply h.word e.geometry
  · exact e.geometry.cell (d := 0) (by rw [frame_eq _ os]; simp)
      (by cases os <;> decide) (by decide)
  · rw [frame_eq _ os]
    exact Nat.le_refl _

end Quic.FrameStream.X86_64
