import Proofs.QuicOnAckX86Notice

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

def flightLog (b : Buffers) : List Event :=
  [⟨b.entry+496,7,[]⟩,
   ⟨b.entry+503,2,[]⟩]

theorem flightScope (e : Loaded l a) : Scoped os.profile a.b (flightLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 496)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 503)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flight (e : Loaded l a) (h : Candidate a q k m u z v n row s 496) :
    ∃ t, Path engine os.profile a.b (flightLog a.b) s t ∧
      Candidate a q k m u z v n row t (if row.info &&& 67108864 = 0 then 513 else 505) := by
  have act := h.cursor.sweep.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+496 := act.pc
  have r0 := at_inst496 (s := u0) e act.frame act.live p0
  let u1 := inst496 u0
  change Path engine os.profile a.b [⟨u0.rip,7,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+503 := by
    change u0.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : Cc.e.eval u1.flags = decide (row.info &&& 67108864 = 0) := by
    change Cc.e.eval (Flags.logic .q (s.regs.rcx &&& 67108864) s.undefBit.1 s.flags) = _
    rw [testBit,h.info]
  have r1 := at_inst503 (s := u1) e act.frame act.live p1
  simp only [inst503,test,decide_eq_true_eq] at r1
  by_cases take : row.info &&& 67108864 = 0
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+513) = true :=
      (e.executable _ (e.geometry.site (d := 513) (by rw [size os];decide))).2
    have tgt : u1.rip+2+(8) = a.b.entry+513 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+513}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.cursor.sweep.bank⟩,h.cursor.index⟩,h.ptr,h.info⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+2 = a.b.entry+505 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+505}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.cursor.sweep.bank⟩,h.cursor.index⟩,h.ptr,h.info⟩

end Quic.OnAck.X86_64
