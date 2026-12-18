import Proofs.QuicOnMaxStreamDataX86Child


namespace Quic.OnMaxStreamData.X86_64

open X86
open Quic.Baseline Quic.OnMaxStreamData.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure Epilogue (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  r13 : s.regs.r13 = a.initial.regs.r13
  r14 : s.regs.r14 = a.initial.regs.r14
  r15 : s.regs.r15 = a.initial.regs.r15
  sp : s.regs.rsp = frameBase (buffers a)

variable {m : Bytes}

theorem Epilogue.atPC (c : Epilogue a m s) {off : Nat}
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

structure Resumed (a : Invocation os) (s : Cpu) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 19
  status : s.regs.rax = 0
  state : s.regs.rbx = a.b.state
  output : s.regs.rbp = a.b.output
  maximum : s.regs.r12 = BitVec.ofNat 64 a.input.maximum.val

theorem resumed (e : Loaded load a) (k : Looking a s)
    (d : Quic.PeerStream.X86_64.Done 0 (nested e k) m t) : Resumed a t := by
  have h : AfterCall os.profile a.b (bytes s.mem) (bytes t.mem) := d.frame.outside
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    intro j hj
    apply Eq.trans _ (k.spill j hj)
    apply h.word e.geometry (save_cell e j hj)
    rw [save_address e j hj]
    unfold saveBase
    rw [show frameBase (buffers a) + 0 = frameBase (buffers a) by bv_omega]
    rw [frame_eq (buffers a) os]
    exact Nat.le_add_right _ _
  have abi := d.abi
  have link : a.b.peer.ret = (buffers a).entry + BitVec.ofNat 64 19 := by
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
    (keep .r13 (by simp [HeapFree.X86_64.preserved])).trans k.r13,
    (keep .r14 (by simp [HeapFree.X86_64.preserved])).trans k.r14,
    (keep .r15 (by simp [HeapFree.X86_64.preserved])).trans k.r15,
    abi.2.1.trans stack⟩,
    d.pc.trans link,d.status,(keep .rbx (by simp [HeapFree.X86_64.preserved])).trans k.state,
    (keep .rbp (by simp [HeapFree.X86_64.preserved])).trans k.output,
    (keep .r12 (by simp [HeapFree.X86_64.preserved])).trans k.maximum⟩

end Quic.OnMaxStreamData.X86_64
