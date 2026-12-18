import Proofs.QuicOnStreamFrameX86Child


namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes}

structure Resumed (a : Invocation os) (s : Cpu) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 63
  status : s.regs.rax = 0
  state : s.regs.r15 = a.b.state
  output : s.regs.r14 = a.b.output
  inputAddr : s.regs.r12 = a.b.request
  payload : s.regs.r13 = a.b.data
  stop : s.regs.rbx = Registered.stop a.input

theorem resumed (e : Loaded load a) (k : Looking a s)
    (d : Quic.PeerStream.X86_64.Done 0 (nested e k) m t) : Resumed a t := by
  have h : AfterCall os.profile a.b (bytes s.mem) (bytes t.mem) := d.frame.outside
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    intro j hj
    apply Eq.trans _ (k.spill j hj)
    apply h.word e.geometry (save_cell e j hj)
    rw [save_address e j hj]
    have above : (saveBase (buffers a)).toNat = (frameBase (buffers a)).toNat + 40 := by
      have := e.geometry.fp_nat
      have lo := e.geometry.below
      have size : Registered.frame os.profile = 88 := by cases os <;> rfl
      unfold writable at lo
      unfold saveBase
      rw [frame_eq _ os]
      simp only [buffers, BitVec.toNat_add, show (40 : Address).toNat = 40 by rfl]
      omega
    rw [above,frame_eq _ os]
    unfold buffers
    omega
  have abi := d.abi
  have link : a.b.peer.ret = (buffers a).entry + BitVec.ofNat 64 63 := by
    rw [e.located.resume]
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
  exact ⟨⟨frame,fun _ _ => rfl,spill,abi.2.2.1,abi.2.2.2.2.trans k.ambient,
    abi.2.1.trans stack⟩,
    d.pc.trans link,d.status,
    (keep .r15 (by simp [HeapFree.X86_64.preserved])).trans k.state,
    (keep .r14 (by simp [HeapFree.X86_64.preserved])).trans k.output,
    (keep .r12 (by simp [HeapFree.X86_64.preserved])).trans k.inputAddr,
    (keep .r13 (by simp [HeapFree.X86_64.preserved])).trans k.payload,
    (keep .rbx (by simp [HeapFree.X86_64.preserved])).trans k.stop⟩

end Quic.OnStreamFrame.X86_64
