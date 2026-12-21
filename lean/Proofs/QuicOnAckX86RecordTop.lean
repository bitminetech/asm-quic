import Proofs.QuicOnAckX86RecordFlags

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

def recordTopLog (b : Buffers) : List Event :=
  [⟨b.entry+474,5,[(.read,b.ranges+8,8)]⟩,
   ⟨b.entry+479,2,[]⟩]

theorem recordTopScope (e : Loaded l a) (fit : 16 ≤ a.b.rangeExtent) : Scoped os.profile a.b (recordTopLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 474)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.ranges+8,8)) (.inr (.inr (.inl (g.rangeHit (d := 8) fit)))))) ?_
  refine Scoped.cons (g.observed (d := 479)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem recordTop (e : Loaded l a) (h : Pending a q k m u z v n row s 474)
    (fit : 16 ≤ a.b.rangeExtent) :
    ∃ t, Path engine os.profile a.b (recordTopLog a.b) s t ∧
      Pending a q k m u z v n row t (if row.number ≠ largest a.b u then 496 else 481) := by
  have g := e.geometry
  have act := h.1.cursor.sweep.active
  have hit := g.rangeHit (d := 8) fit
  have size8 := subvalid g.pairs hit
  let u0 := s
  have p0 : u0.rip = a.b.entry+474 := act.pc
  have val : s.mem.readSize .q (s.regs.r12+8) = largest a.b u := by
    erw [act.ranges,read_word _ _ size8]
    exact h.1.cursor.sweep.bank.largest g fit
  have r0 := at_inst474 (s := u0) e act.frame act.live p0
  let u1 := inst474 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.r12+8,8)]⟩] u0 u1 at r0
  rw [p0,act.ranges] at r0
  have p1 : u1.rip = a.b.entry+479 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : Cc.ne.eval u1.flags = decide (row.number ≠ largest a.b u) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rdx (s.mem.readSize .q (s.regs.r12+8)) s.flags) = _
    rw [cmpNE,val,h.2]
  have r1 := at_inst479 (s := u1) e act.frame act.live p1
  simp only [inst479,check,decide_eq_true_eq] at r1
  by_cases take : row.number ≠ largest a.b u
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+496) = true :=
      (e.executable _ (e.geometry.site (d := 496) (by rw [size os];decide))).2
    have tgt : u1.rip+2+(15) = a.b.entry+496 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+496}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),⟨⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.1.cursor.sweep.bank⟩,
      h.1.cursor.index⟩,h.1.ptr,h.1.info⟩,h.2⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+2 = a.b.entry+481 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+481}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),⟨⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.1.cursor.sweep.bank⟩,
      h.1.cursor.index⟩,h.1.ptr,h.1.info⟩,h.2⟩

end Quic.OnAck.X86_64
