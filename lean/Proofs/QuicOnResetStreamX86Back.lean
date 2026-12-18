import Proofs.QuicOnResetStreamX86Execute
import Proofs.QuicOnResetStreamSafe


namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure Exiting (a : Invocation os) (s : Cpu) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 149
  status : s.regs.rax = 0

theorem dropBack (e : Loaded load a) (lease : DropLease a) (k : Dropping a s)
    {q : InputAt a s} {es : List Event} (done : FinishedDrop a s q es t) :
    Exiting a t ∧ wordAt (bytes t.mem) a.b.output = creditError a.input ∧
      wordAt (bytes t.mem) (a.b.output+8) = selected a.input := by
  have g := e.geometry
  have coords := dropCoords e k q
  have ran := Quic.StreamDropRx.X86_64.as_run (dropReady e lease k q) done
  have back := dropReturn e.located e.link e.incoming.1
  obtain ⟨_,_,_,_,loop⟩ := done.loop
  have kept := loop.mem
  rw [coords] at kept
  have link : a.b.dropResume os.profile = (buffers a).entry + BitVec.ofNat 64 149 := by cases os <;> rfl
  have frame : Framed a t := by
    apply k.frame.extend
    intro v away
    cases os <;> exact kept v (fun bad => away (g.dropWrites bad))
  have savedMem : Kept os.profile a.b (bytes s.mem) (bytes t.mem) := by
    intro v hv
    have outside : t.mem.read v = s.mem.read v := by
      cases os <;> exact kept v (fun bad => bad.elim hv.1 hv.2)
    exact (Quic.StreamAdvance.X86_64.bytes_address _ v).trans ((congrArg UInt8.ofBitVec outside).trans
      (Quic.StreamAdvance.X86_64.bytes_address _ v).symm)
  refine ⟨?_,(savedMem.answer g g.answerWords.1).trans k.after.code,
    (savedMem.answer g g.answerWords.2.1).trans k.after.offset⟩
  have h := savedMem.after g
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    intro j hj
    apply Eq.trans _ (k.spill j hj)
    apply h.word e.geometry (save_cell e j hj)
    rw [save_address e j hj]
    unfold saveBase
    rw [show frameBase (buffers a) + 0 = frameBase (buffers a) by bv_omega]
    rw [frame_eq (buffers a) os]
    exact Nat.le_add_right _ _
  have stack : s.regs.rsp + 8 = frameBase (buffers a) := by
    rw [k.sp,Buffers.childSP,← frame_eq a.b os]
    cases os <;> exact BitVec.sub_add_cancel _ _
  have pc : t.rip = a.b.dropResume os.profile := by
    rw [back]
    cases os <;> exact ran.2
  have abi : t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧
      (∀ j, Quic.HeapFree.X86_64.preserved j → t.regs.get j = s.regs.get j) ∧
      Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := by
    cases os <;> exact ⟨loop.sp,loop.live,loop.regs,loop.env⟩
  have keep := abi.2.2.1
  exact ⟨⟨frame,fun _ _ => rfl,spill,abi.2.1,abi.2.2.2.trans k.ambient,
    (keep .r13 (by simp [HeapFree.X86_64.preserved])).trans k.r13,
    (keep .r14 (by simp [HeapFree.X86_64.preserved])).trans k.r14,
    (keep .r15 (by simp [HeapFree.X86_64.preserved])).trans k.r15,abi.1.trans stack⟩,
    pc.trans link,loop.status⟩

end Quic.OnResetStream.X86_64
