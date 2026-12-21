import Proofs.QuicFrameAckX86EcnCheck
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86EcnSites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def ecnBackLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+658,8,[(.read,cell os.profile b 152,8)]⟩,
   ⟨b.entry+666,5,[(.read,cell os.profile b 72,8)]⟩]

theorem ecnBackScope (e : Loaded l a) : Scoped os.profile a.b (ecnBackLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 658)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 152,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 152) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 666)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 72,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 72) (by cases os <;> decide) (by decide)))))))) ?_
  exact .empty

theorem ecnBack (e : Loaded l a) {q : Input} {u0 : Cpu} {next : Address}
    (act : Active a q u0 658)
    (pkt : wordAt (bytes u0.mem) (cell os.profile a.b 152) = a.b.packet)
    (pos : wordAt (bytes u0.mem) (cell os.profile a.b 72) = next)
    :
    ∃ t, Path engine os.profile a.b (ecnBackLog os a.b) u0 t ∧
      Active a q t 671 ∧
      bytes t.mem = bytes u0.mem ∧
      t.regs.rbp = a.b.packet + next := by
  have g := e.geometry
  have p0 := act.pc
  have loc0 : u0.regs.rsp+152 = cell os.profile a.b 152 := congrArg (fun y : Address => y+152) act.sp
  have val0 : u0.mem.readSize .q (u0.regs.rsp+152) = a.b.packet := by
    rw [loc0,read_word _ _ (g.frameFit (d := 152) (by cases os <;> decide))]
    exact pkt
  let u1 := inst658 u0
  have r0 := at_inst658 (s := u0) e act.frame act.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get,p0] at r0
  change Path engine os.profile a.b [⟨a.b.entry+658,8,[(.read,u0.regs.rsp+152,8)]⟩] u0 u1 at r0
  rw [loc0] at r0
  have p1 : u1.rip = a.b.entry+666 := by
    change u0.rip+8 = _
    rw [p0,BitVec.add_assoc];rfl
  have loc1 : u1.regs.rsp+72 = cell os.profile a.b 72 := congrArg (fun y : Address => y+72) act.sp
  have val1 : u1.mem.readSize .q (u1.regs.rsp+72) = next := by
    rw [loc1,read_word _ _ (g.frameFit (d := 72) (by cases os <;> decide))]
    exact pos
  let u2 := inst666 u1
  have r1 := at_inst666 (s := u1) e act.frame act.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get,p1] at r1
  change Path engine os.profile a.b [⟨a.b.entry+666,5,[(.read,u1.regs.rsp+72,8)]⟩] u1 u2 at r1
  rw [loc1] at r1
  have p2 : u2.rip = a.b.entry+671 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  exact ⟨_,r0.append (r1),⟨act.frame,p2,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,
    (by rw [← val0,← val1];rfl)⟩

end Quic.FrameAck.X86_64
