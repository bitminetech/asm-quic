import Proofs.QuicStreamNewX86Push
import Proofs.QuicStreamNewProgress

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def connectLog (p : Buffers) : List Event :=
  [⟨p.entry + 10, 4, []⟩,
   ⟨p.entry + 14, 3, []⟩,
   ⟨p.entry + 17, 3, []⟩]

theorem connect (e : Loaded load a) (c : Pushed a s 0 10) :
    ∃ t, Runs a (connectLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.rip = (buffers a).entry + 20 ∧
      t.regs.rbp = (buffers a).offset ∧ t.regs.rsi = (buffers a).offset ∧ t.regs.rdi = (buffers a).state := by
  obtain ⟨view,spill⟩ := c.saving.done
  have off : s.regs.rsi = (buffers a).offset := congrArg (·.rsi) c.regs
  have st : s.regs.rdi = (buffers a).state := congrArg (·.rdi) c.regs
  have stack : s.regs.rsp - 56 = frameBase (buffers a) := by
    rw [c.sp]; unfold frameBase; bv_omega
  have p6 : At a s 10 := c.atPC
  let u7 := op4883ec38 s
  have r6 := site6 e p6
  have p7 : At a u7 14 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s.rip + 4 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  let u8 := op4989ff u7
  have r7 := site7 e p7
  have p8 : At a u8 17 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u7.rip + 3 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := op4889f5 u8
  have r8 := site8 e p8
  have p9 : At a u9 20 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u8.rip + 3 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl

  have path := (r6.append r7).append r8
  simp only [observe,p6.pc,p7.pc,p8.pc,List.cons_append,List.nil_append] at path
  exact ⟨u9,path,⟨p9.frame,view,spill,p9.live,c.ambient,stack,st⟩,p9.pc,off,off,st⟩

end Quic.StreamNew.X86_64
