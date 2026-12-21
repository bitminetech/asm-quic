import Proofs.QuicOnAckX86MarkRow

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

def nextRowLog (b : Buffers) : List Event :=
  [⟨b.entry+305,4,[]⟩,
   ⟨b.entry+309,3,[]⟩,
   ⟨b.entry+312,2,[]⟩]

theorem nextRowScope (e : Loaded l a) : Scoped os.profile a.b (nextRowLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 305)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 309)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 312)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem nextRow (e : Loaded l a) (h : Walking a q k m u z v n s 305) :
    ∃ t, Path engine os.profile a.b (nextRowLog a.b) s t ∧
      Walking a q k m u z (v+24) (n-1) t 209 := by
  have act := h.sweep.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+305 := act.pc
  have r0 := at_inst305 (s := u0) e act.frame act.live p0
  let u1 := inst305 u0
  change Path engine os.profile a.b [⟨u0.rip,4,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+309 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst309 (s := u1) e act.frame act.live p1
  let u2 := inst309 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+312 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst312 (s := u2) e act.frame act.live p2
  have canon : canonical (a.b.entry+209) = true :=
    (e.executable _ (e.geometry.site (d := 209) (by rw [size os];decide))).2
  have tgt : u2.rip+2+(-105) = a.b.entry+209 := by
    rw [p2];simp only [BitVec.add_assoc];rfl
  unfold inst312 at r2
  erw [tgt,Cpu.setRipChecked,if_pos canon] at r2
  let t := {u2 with rip := a.b.entry+209}
  change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 t at r2
  rw [p2] at r2
  refine ⟨t,r0.append (r1.append r2),⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.sweep.bank⟩,?_,?_⟩
  · change s.regs.rax+24 = _
    rw [h.ptr]
  · change s.regs.rdi-1 = _
    rw [h.left]

end Quic.OnAck.X86_64
