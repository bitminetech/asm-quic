import Proofs.QuicOnAckX86TimerPublic

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def prepareTimerLog (b : Buffers) : List Event :=
  [⟨b.entry+912,3,[]⟩,
   ⟨b.entry+915,7,[]⟩]

theorem prepareTimerScope (e : Loaded l a) : Scoped os.profile a.b (prepareTimerLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 912)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 915)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem prepareTimer (e : Loaded l a)
    (h : Late a q m s 912) :
    ∃ t, Path engine os.profile a.b (prepareTimerLog a.b) s t ∧
      Late a q m t 922 ∧ t.regs.rdi = a.b.connection ∧ t.regs.rsi = a.b.clock := by
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+912 := act.pc
  have r0 := at_inst912 (s := u0) e act.frame act.live p0
  let u1 := inst912 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+915 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst915 (s := u1) e act.frame act.live p1
  let u2 := inst915 u1
  change Path engine os.profile a.b [⟨u1.rip,7,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+922 := by
    change u1.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨u2,.append r0 r1,⟨⟨act.frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,
    act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩,act.connection,?_⟩
  change s.regs.r15+208 = _
  rw [act.arena];rfl

end Quic.OnAck.X86_64
