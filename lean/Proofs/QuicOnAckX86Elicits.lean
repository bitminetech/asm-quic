import Proofs.QuicOnAckX86SaveSend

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

private theorem byteTest (w : Address) (u : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .b (Value.trunc .b w &&& 2) u f) = decide (w &&& 2 = 0) := by
  change ((Value.trunc .b (Value.trunc .b w &&& 2)) == 0) = _
  have eq : Value.trunc .b (Value.trunc .b w &&& 2) = w &&& 2 := by
    simp only [Value.trunc,Size.mask]
    rw [BitVec.and_assoc,BitVec.and_assoc];rfl
  rw [eq]
  exact Bool.eq_iff_iff.mpr (by simp)

def elicitsLog (b : Buffers) : List Event :=
  [⟨b.entry+455,3,[]⟩,
   ⟨b.entry+458,4,[]⟩,
   ⟨b.entry+462,4,[]⟩,
   ⟨b.entry+466,2,[]⟩]

theorem elicitsScope (e : Loaded l a) : Scoped os.profile a.b (elicitsLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 455)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 458)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 462)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 466)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem elicits (e : Loaded l a) (h : Pending a q k m u z v n row s 455) :
    ∃ t, Path engine os.profile a.b (elicitsLog a.b) s t ∧
      Pending a q k m u z v n row t (if (row.info >>> 24) &&& 2 = 0 then 474 else 468) := by
  have act := h.1.cursor.sweep.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+455 := act.pc
  have r0 := at_inst455 (s := u0) e act.frame act.live p0
  let u1 := inst455 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+458 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst458 (s := u1) e act.frame act.live p1
  let u2 := inst458 u1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+462 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst462 (s := u2) e act.frame act.live p2
  let u3 := inst462 u2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+466 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have test : Cc.e.eval u3.flags = decide ((row.info >>> 24) &&& 2 = 0) := by
    change Cc.e.eval (Flags.logic .b (Value.trunc .b (s.regs.rcx >>> 24) &&& 2) u2.undefBit.1 u2.flags) = _
    rw [byteTest,h.1.info]
  have r3 := at_inst466 (s := u3) e act.frame act.live p3
  simp only [inst466,test,decide_eq_true_eq] at r3
  by_cases take : (row.info >>> 24) &&& 2 = 0
  · rw [if_pos take] at r3 ⊢
    have canon : canonical (a.b.entry+474) = true :=
      (e.executable _ (e.geometry.site (d := 474) (by rw [size os];decide))).2
    have tgt : u3.rip+2+(6) = a.b.entry+474 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r3
    let t := {u3 with rip := a.b.entry+474}
    change Path engine os.profile a.b [⟨u3.rip,2,[]⟩] u3 t at r3
    rw [p3] at r3
    exact ⟨t,r0.append (r1.append (r2.append (r3))),⟨⟨⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.1.cursor.sweep.bank⟩,h.1.cursor.index⟩,h.1.ptr,h.1.info⟩,h.2⟩⟩
  · rw [if_neg take] at r3 ⊢
    have tgt : u3.rip+2 = a.b.entry+468 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r3
    let t := {u3 with rip := a.b.entry+468}
    change Path engine os.profile a.b [⟨u3.rip,2,[]⟩] u3 t at r3
    rw [p3] at r3
    exact ⟨t,r0.append (r1.append (r2.append (r3))),⟨⟨⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.1.cursor.sweep.bank⟩,h.1.cursor.index⟩,h.1.ptr,h.1.info⟩,h.2⟩⟩

end Quic.OnAck.X86_64
