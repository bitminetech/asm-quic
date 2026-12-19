import Proofs.QuicFrameStreamARM64Child


namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes}

structure Resumed (a : Invocation os) (x : Header) (s : State) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 228
  status : reg s 0 = 0
  output : reg s 21 = a.b.output
  next : reg s 23 = BitVec.ofNat 64 x.next

theorem resumed (e : Loaded load a) {x : Header} (o : Owned a.input) (k : Looking a x s)
    (d : Quic.OnStreamFrame.ARM64.Done 0 (nested e o k) m t) : Resumed a x t := by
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
  have link : a.b.inner.ret = (buffers a).entry + BitVec.ofNat 64 228 := by
    rw [e.geometry.receiverReturn]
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
    ⟨(keep 18 (by decide)).trans k.reserved.1,rfl⟩,(keep 25 (by decide)).trans k.x25,
    (keep 26 (by decide)).trans k.x26,(keep 27 (by decide)).trans k.x27,
    (keep 28 (by decide)).trans k.x28,abi.2.1.trans sp⟩,
    d.pc.trans link,d.status,(keep 21 (by decide)).trans k.output,(keep 23 (by decide)).trans k.next⟩

end Quic.FrameStream.ARM64
