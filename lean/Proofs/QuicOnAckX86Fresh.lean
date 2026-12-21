import Proofs.QuicOnAckX86Dword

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

structure Covered (a : Invocation os) (q : Request) (k : SpaceID)
    (m u : Bytes) (z : Evidence) (v n : Address) (row : Receipt) (s : Cpu) (i : Nat) : Prop where
  walk : Walking a q k m u z v n s i
  number : s.regs.rdx = row.number

theorem infoShort (e : Loaded l a) (data : RowData a.b u v row) :
    Quic.HeapFree.Registered.inside a.b.state (v+16) 4 := by
  have hit := data.hit e.geometry (d := 16) (by decide)
  change Quic.HeapFree.Registered.inside a.b.state (v+16) 8 at hit
  unfold Quic.HeapFree.Registered.inside at *
  omega

def freshLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+261,3,[(.read,v+16,4)]⟩,
   ⟨b.entry+264,3,[]⟩,
   ⟨b.entry+267,3,[]⟩,
   ⟨b.entry+270,2,[]⟩]

theorem freshScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (freshLog a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 261)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v+16,4)) (.inl (infoShort e data)))) ?_
  refine Scoped.cons (g.observed (d := 264)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 267)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 270)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem fresh (e : Loaded l a) (h : Covered a q k m u z v n row s 261)
    (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (freshLog a.b v) s t ∧
      Covered a q k m u z v n row t (if row.info &&& 12 ≠ 8 then 300 else 272) := by
  have act := h.walk.sweep.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+261 := act.pc
  have r0 := at_inst261 (s := u0) e act.frame act.live p0
  let u1 := inst261 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,3,[(.read,u0.regs.rax+16,4)]⟩] u0 u1 at r0
  rw [p0,h.walk.ptr] at r0
  have p1 : u1.rip = a.b.entry+264 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst264 (s := u1) e act.frame act.live p1
  let u2 := inst264 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+267 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst267 (s := u2) e act.frame act.live p2
  let u3 := inst267 u2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+270 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have val : s.mem.readSize .q (s.regs.rax+16) = row.info := by
    have hit := data.hit e.geometry (d := 16) (by decide)
    erw [h.walk.ptr,read_word _ _ (subvalid e.geometry.state hit)]
    exact (h.walk.sweep.bank.stateWord e.geometry hit).trans data.info
  have check : Cc.ne.eval u3.flags = decide (row.info &&& 12 ≠ 8) := by
    rw [← val]
    exact freshTest s.mem (s.regs.rax+16) u2.flags
  have r3 := at_inst270 (s := u3) e act.frame act.live p3
  simp only [inst270,check,decide_eq_true_eq] at r3
  by_cases take : row.info &&& 12 ≠ 8
  · rw [if_pos take] at r3 ⊢
    have canon : canonical (a.b.entry+300) = true :=
      (e.executable _ (e.geometry.site (d := 300) (by rw [size os];decide))).2
    have tgt : u3.rip+2+(28) = a.b.entry+300 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r3
    let t := {u3 with rip := a.b.entry+300}
    change Path engine os.profile a.b [⟨u3.rip,2,[]⟩] u3 t at r3
    rw [p3] at r3
    exact ⟨t,r0.append (r1.append (r2.append (r3))),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.walk.sweep.bank⟩,
      h.walk.ptr,h.walk.left⟩,h.number⟩
  · rw [if_neg take] at r3 ⊢
    have tgt : u3.rip+2 = a.b.entry+272 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r3
    let t := {u3 with rip := a.b.entry+272}
    change Path engine os.profile a.b [⟨u3.rip,2,[]⟩] u3 t at r3
    rw [p3] at r3
    exact ⟨t,r0.append (r1.append (r2.append (r3))),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.walk.sweep.bank⟩,
      h.walk.ptr,h.walk.left⟩,h.number⟩

end Quic.OnAck.X86_64
