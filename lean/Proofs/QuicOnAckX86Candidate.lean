import Proofs.QuicOnAckX86RecordFlag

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

def recordSpace (row : Receipt) := (row.info >>> 16) &&& 255

structure Candidate (a : Invocation os) (q : Request) (k : SpaceID) (m u : Bytes)
    (z : Evidence) (v n : Address) (row : Receipt) (s : Cpu) (pc : Nat) : Prop where
  cursor : Indexed a q k m u z n s pc
  ptr : s.regs.rax = v
  info : s.regs.rcx = row.info

abbrev Pending (a : Invocation os) (q : Request) (k : SpaceID) (m u : Bytes)
    (z : Evidence) (v n : Address) (row : Receipt) (s : Cpu) (pc : Nat) : Prop :=
  Candidate a q k m u z v n row s pc ∧ s.regs.rdx = row.number

private theorem packetMask (w : Address) : Value.trunc .d (Value.trunc .d w &&& 255) = w &&& 255 := by
  simp only [Value.trunc,Size.mask]
  rw [BitVec.and_assoc,BitVec.and_assoc];rfl

def packetKeyLog (b : Buffers) : List Event :=
  [⟨b.entry+390,3,[]⟩,
   ⟨b.entry+393,4,[]⟩,
   ⟨b.entry+397,6,[]⟩,
   ⟨b.entry+403,3,[]⟩,
   ⟨b.entry+406,2,[]⟩]

theorem packetKeyScope (e : Loaded l a) : Scoped os.profile a.b (packetKeyLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 390)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 393)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 397)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 403)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 406)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem packetKey (e : Loaded l a) (h : Candidate a q k m u z v n row s 390) :
    ∃ t, Path engine os.profile a.b (packetKeyLog a.b) s t ∧
      Candidate a q k m u z v n row t (if recordSpace row ≠ q.space then 323 else 408) := by
  have act := h.cursor.sweep.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+390 := act.pc
  have r0 := at_inst390 (s := u0) e act.frame act.live p0
  let u1 := inst390 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+393 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst393 (s := u1) e act.frame act.live p1
  let u2 := inst393 u1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+397 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst397 (s := u2) e act.frame act.live p2
  let u3 := inst397 u2
  change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+403 := by
    change u2.rip+6 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst403 (s := u3) e act.frame act.live p3
  let u4 := inst403 u3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+406 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  have check : Cc.ne.eval u4.flags = decide (recordSpace row ≠ q.space) := by
    change Cc.ne.eval (Flags.sub .q (Value.trunc .d (Value.trunc .d (s.regs.rcx >>> 16) &&& 255)) s.regs.rbp u3.flags) = _
    rw [cmpNE,packetMask,h.info,act.space];rfl
  have r4 := at_inst406 (s := u4) e act.frame act.live p4
  simp only [inst406,check,decide_eq_true_eq] at r4
  by_cases take : recordSpace row ≠ q.space
  · rw [if_pos take] at r4 ⊢
    have canon : canonical (a.b.entry+323) = true :=
      (e.executable _ (e.geometry.site (d := 323) (by rw [size os];decide))).2
    have tgt : u4.rip+2+(-85) = a.b.entry+323 := by
      rw [p4];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r4
    let t := {u4 with rip := a.b.entry+323}
    change Path engine os.profile a.b [⟨u4.rip,2,[]⟩] u4 t at r4
    rw [p4] at r4
    exact ⟨t,r0.append (r1.append (r2.append (r3.append (r4)))),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.cursor.sweep.bank⟩,h.cursor.index⟩,h.ptr,h.info⟩
  · rw [if_neg take] at r4 ⊢
    have tgt : u4.rip+2 = a.b.entry+408 := by
      rw [p4];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r4
    let t := {u4 with rip := a.b.entry+408}
    change Path engine os.profile a.b [⟨u4.rip,2,[]⟩] u4 t at r4
    rw [p4] at r4
    exact ⟨t,r0.append (r1.append (r2.append (r3.append (r4)))),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.cursor.sweep.bank⟩,h.cursor.index⟩,h.ptr,h.info⟩

end Quic.OnAck.X86_64
