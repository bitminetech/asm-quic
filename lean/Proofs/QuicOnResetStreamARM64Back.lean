import Proofs.QuicOnResetStreamARM64Preserve
import Proofs.QuicOnResetStreamSafe


namespace Quic.OnResetStream.ARM64

open Arm64
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Exiting (a : Invocation os) (s : State) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 168
  status : reg s 0 = 0

theorem dropBack (e : Loaded load a) (lease : DropLease a) (k : Dropping a s)
    {q : InputAt a s} {es : List Event} (done : FinishedDrop a s q es t) :
    Exiting a t ∧ wordAt (bytes t.mem) a.b.output = creditError a.input ∧
      wordAt (bytes t.mem) (a.b.output+8) = selected a.input := by
  have g := e.geometry
  have coords := dropCoords e k q
  have ran := Quic.StreamDropRx.ARM64.as_run (dropReady e lease k q) done
  have back := dropReturn e.located e.link e.incoming.1
  obtain ⟨_,_,_,_,loop⟩ := done.loop
  have kept := loop.mem
  rw [coords] at kept
  have link : a.b.dropResume os.profile = (buffers a).entry + BitVec.ofNat 64 168 := by cases os <;> rfl
  have frame : Framed a t := by
    apply k.frame.extend
    refine ⟨?_,?_,?_⟩
    · intro v away
      cases os <;> exact kept.outside v (fun bad => away (g.dropWrites bad))
    · cases os <;> exact kept.perm
    · cases os <;> exact kept.readable
  have savedMem : Kept os.profile a.b (bytes s.mem) (bytes t.mem) := by
    intro v hv
    have outside : t.mem.read8 v = s.mem.read8 v := by
      cases os <;> exact kept.outside v (fun bad => bad.elim hv.1 hv.2)
    exact (Quic.StreamAdvance.ARM64.bytes_address _ v).trans ((congrArg UInt8.ofBitVec outside).trans
      (Quic.StreamAdvance.ARM64.bytes_address _ v).symm)
  refine ⟨?_,(savedMem.answer g g.answerWords.1).trans k.after.code,
    (savedMem.answer g g.answerWords.2.1).trans k.after.offset⟩
  have h := savedMem.after g
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    intro j hj
    apply Eq.trans _ (k.spill j hj)
    apply h.word e.geometry (save_cell e j hj)
    rw [save_address e j hj]
    unfold saveBase

    rw [frame_eq (buffers a) os]
    exact Nat.le_add_right _ _
  have sp : s.sp = frameBase (buffers a) := by
    rw [k.sp,Buffers.childSP,← frame_eq a.b os]
    change frameBase a.b - BitVec.ofNat 64 os.profile.stack = frameBase a.b
    rw [show os.profile.stack = 0 by cases os <;> rfl]; bv_omega
  have pc : t.pc = a.b.dropResume os.profile := by
    rw [back]
    cases os <;> exact ran.2
  have run := done.checked.steps
  have scope := done.scope
  rw [coords] at run scope
  have sys : (t.tpidrEl0,t.fpsr) = (s.tpidrEl0,s.fpsr) := by
    cases os <;> exact system e lease run scope k.frame
  have abi : t.sp = s.sp ∧ t.status = .Running ∧ t.vregs = s.vregs ∧
      ∀ j : BitVec 5, 18 ≤ j.toNat → t.regs.read j = s.regs.read j := by
    cases os <;> exact ⟨loop.sp,loop.live,loop.vec,loop.regs⟩
  have keep := abi.2.2.2
  exact ⟨⟨frame,fun _ _ => rfl,spill,abi.2.1,abi.2.2.1.trans k.vector,
    (congrArg Prod.fst sys).trans k.thread,(congrArg Prod.snd sys).trans k.fpsr,
    ⟨(keep 18 (by decide)).trans k.reserved.1,rfl⟩,
    abi.1.trans sp⟩,
    pc.trans link,loop.status⟩

end Quic.OnResetStream.ARM64
