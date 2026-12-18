import Proofs.QuicOnStopSendingARM64Child


namespace Quic.OnStopSending.ARM64

open Arm64
open Quic.Baseline Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Epilogue (a : Invocation os) (m : Bytes) (s : State) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.status = .Running
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧
    reg s 31 = reg a.initial 31
  x25 : reg s 25 = reg a.initial 25
  x26 : reg s 26 = reg a.initial 26
  x27 : reg s 27 = reg a.initial 27
  x28 : reg s 28 = reg a.initial 28
  sp : s.sp = frameBase (buffers a)

variable {m : Bytes}

theorem Epilogue.atPC (c : Epilogue a m s) {off : Nat}
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

structure Resumed (a : Invocation os) (s : State) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 36
  status : reg s 0 = 0
  state : reg s 19 = a.b.state
  output : reg s 20 = a.b.output
  errorCode : reg s 21 = BitVec.ofNat 64 a.input.errorCode.val

theorem resumed (e : Loaded load a) (k : Looking a s)
    (d : Quic.PeerStream.ARM64.Done 0 (nested e k) m t) : Resumed a t := by
  have h : AfterCall os.profile a.b (bytes s.mem) (bytes t.mem) := d.frame.outside
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    intro j hj
    apply Eq.trans _ (k.spill j hj)
    apply h.word e.geometry (save_cell e j hj)
    rw [save_address e j hj]
    unfold saveBase

    rw [frame_eq (buffers a) os]
    exact Nat.le_add_right _ _
  have abi := d.abi
  have link : a.b.peer.ret = (buffers a).entry + BitVec.ofNat 64 36 := by
    rw [e.located.resume]
    cases os <;> rfl
  have frame : Framed a t := by
    apply k.frame.extend
    have f := d.frame
    refine ⟨?_,f.perm,f.readable⟩
    intro v away
    apply MemoryFrame.outside f v
    exact fun bad => away (bad.imp id (fun q => q.imp id (fun hit => submem e.geometry.innerScratch hit)))
  have sp : s.sp = frameBase (buffers a) := by
    rw [k.sp,Buffers.childSP,← frame_eq a.b os]
    change frameBase a.b - BitVec.ofNat 64 os.profile.stack = frameBase a.b
    rw [show os.profile.stack = 0 by cases os <;> rfl]; bv_omega
  have keep := abi.2.2.2.2.2.2.1
  exact ⟨⟨frame,fun _ _ => rfl,spill,abi.2.2.1,abi.2.2.2.1.trans k.vector,
    abi.2.2.2.2.1.trans k.thread,abi.2.2.2.2.2.1.trans k.fpsr,
    ⟨(keep 18 (by decide)).trans k.reserved.1,rfl⟩,
    (keep 25 (by decide)).trans k.x25,
    (keep 26 (by decide)).trans k.x26,
    (keep 27 (by decide)).trans k.x27,
    (keep 28 (by decide)).trans k.x28,abi.2.1.trans sp⟩,
    d.pc.trans link,d.status,(keep 19 (by decide)).trans k.state,
    (keep 20 (by decide)).trans k.output,(keep 21 (by decide)).trans k.errorCode⟩

end Quic.OnStopSending.ARM64
