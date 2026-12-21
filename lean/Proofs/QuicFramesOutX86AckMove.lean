import Proofs.QuicFramesOutX86ClearAck

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {flags : UInt64}

def ackMoveLog (b : Buffers) : List Event :=
  [⟨b.entry+250,8,[]⟩]

theorem ackMoveScope (e : Loaded l a) : Scoped os.profile a.b (ackMoveLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 250)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem leaCursor (b : Buffers) (v : Address) :
    b.limit + v + 18446744073709550432 = b.output + v := by
  rw [BitVec.add_assoc,BitVec.add_comm v,← BitVec.add_assoc]
  have eq := ackOutput b
  rw [BitVec.sub_eq_add_neg] at eq
  exact congrArg (fun a : Address => a + v) eq

def setCursor (s : Cpu) (v : Address) : Cpu :=
  {s with regs := {s.regs with r12 := v},rip := s.rip+8}

theorem setCursorActive (h : Active a s 250 0) (v : Address) (ptr : v = a.b.atByte n) :
    (setCursor s v).mem = s.mem ∧ Active a (setCursor s v) 258 n := by
  have pc : s.rip+8 = a.b.entry+258 := by rw [h.pc,BitVec.add_assoc];rfl
  exact ⟨rfl,⟨h.frame,pc,h.sp,h.arena,h.sprec,h.space,h.connection,ptr,h.limit,h.live,h.direction,h.ambient⟩⟩

theorem ackMoveCore {v : Address} (e : Loaded l a) (h : Active a s 250 0)
    (value : s.regs.rax = v) (cursor : a.b.output + v = a.b.atByte n) :
    ∃ t, Path engine os.profile a.b (ackMoveLog a.b) s t ∧ t.mem = s.mem ∧ Active a t 258 n := by
  let u := inst250 s
  have path := at_inst250 e h.frame h.live h.pc
  change Path engine os.profile a.b [⟨s.rip,8,[]⟩] s u at path
  rw [h.pc] at path
  have ptr : s.regs.r13 + s.regs.rax + 18446744073709550432 = a.b.atByte n := by
    rw [h.limit,value,leaCursor,cursor]
  exact ⟨u,path,setCursorActive h _ ptr⟩

theorem ackMove (e : Loaded l a) (h : Active a s 250 0)
    (value : s.regs.rax = ackValue a.b) (nonzero : ackValue a.b ≠ 0) :
    ∃ t, Path engine os.profile a.b (ackMoveLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t 258 (ackPayload a.b).length :=
  ackMoveCore e h value (ackCursor nonzero)

end Quic.FramesOut.X86_64
