import Proofs.QuicOnStreamFrameARM64Child


namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes}

structure Resumed (a : Invocation os) (s : State) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 72
  status : reg s 0 = 0
  state : reg s 19 = a.b.state
  output : reg s 22 = a.b.output
  inputAddr : reg s 20 = a.b.request
  payload : reg s 21 = a.b.data
  offset : reg s 23 = first a.input
  stop : reg s 24 = Registered.stop a.input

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
  have link : a.b.peer.ret = (buffers a).entry + BitVec.ofNat 64 72 := by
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
    ⟨(keep 18 (by decide)).trans k.reserved.1,rfl⟩,abi.2.1.trans sp⟩,
    d.pc.trans link,d.status,(keep 19 (by decide)).trans k.state,
    (keep 22 (by decide)).trans k.output,(keep 20 (by decide)).trans k.inputAddr,
    (keep 21 (by decide)).trans k.payload,(keep 23 (by decide)).trans k.offset,
    (keep 24 (by decide)).trans k.stop⟩

end Quic.OnStreamFrame.ARM64
