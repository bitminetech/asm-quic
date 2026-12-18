import Proofs.QuicRecordSentX86CopySetup

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure CopyReady (a : Invocation os) (s : Cpu) : Prop where
  held : Held a (placed a.b (original a) a.x.header) s
  flags : s.regs.r13 = BitVec.ofNat 64 a.x.flags
  amount : wordAt (bytes s.mem) (a.b.length os.profile) = BitVec.ofNat 64 a.x.refBytes
  pc : s.rip = a.b.copy
  link : s.mem.readSize .q (frameBase a.b - 8) = a.b.entry + 159
  destination : s.regs.rdi = a.b.slot a.x + 24
  source : s.regs.rsi = a.b.request + 48
  size : s.regs.rdx = a.b.length os.profile
  sp : s.regs.rsp = frameBase a.b - 8

def copyCallLog (p : Buffers) : List Event :=
  [⟨p.entry + 154, 5, [(.write,frameBase p - 8,8)]⟩]

theorem enter_copy (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.header) s)
    (flags : s.regs.r13 = BitVec.ofNat 64 a.x.flags) (amt : wordAt (bytes s.mem) (a.b.length os.profile) = BitVec.ofNat 64 a.x.refBytes)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 154)
    (state : s.regs.rdi = a.b.slot a.x + 24) (handle : s.regs.rsi = a.b.request + 48)
    (size : s.regs.rdx = a.b.length os.profile) :
    ∃ t, Runs a (copyCallLog a.b) s t ∧ CopyReady a t := by
  let t := ope8f15affff s
  have target : s.rip + 5 + (-42255) = a.b.copy := by rw [pc]; exact copy_target e
  have run := site38 e (c.atPC pc) (by rw [target]; exact copy_canonical e)
  obtain ⟨frame,view,spill,link,mem⟩ := nested_return e c (s.rip+5) (t := t) rfl
  refine ⟨t,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.state,c.request,c.conn⟩,
    flags,?_,target,?_,state,handle,size,congrArg (· - 8) c.sp⟩
  · simp only [observe,pc,c.sp] at run
    exact run
  · rw [mem,wordPreserved _ _ _ _ (Or.inl (by
      have below := (nested_cell e).2
      rw [frame_eq _ os] at below
      unfold buffers at below
      have pos := e.geometry.length.2.1
      rw [frame_eq _ os]
      unfold buffers
      omega))]
    exact amt
  · rw [link,pc,BitVec.add_assoc]
    rfl

end Quic.RecordSent.X86_64
