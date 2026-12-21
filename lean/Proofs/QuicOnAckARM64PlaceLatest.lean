import Proofs.QuicOnAckARM64Elapsed

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}


def ackDelay (q : Request) := if q.space ≠ 2 then 0 else q.delay

structure Sampled (a : Invocation os) (q : Request) (k : SpaceID) (m u : Bytes)
    (z : Evidence) (v : Address) (s : Arm64.State) (i : Nat) : Prop where
  active : Active a q s i
  bank : Installed os.profile a.b u (bytes s.mem) ((16,v)::localSlots a q k m z)
  batch : reg s 25 = z.flags
  selected : reg s 26 = k.ptr a.b

def placeLatestLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+576,4,[]⟩,
   ⟨b.entry+580,4,[]⟩,
   ⟨b.entry+584,4,[]⟩,
   ⟨b.entry+588,4,[(.write,cell p b 16,8)]⟩]

theorem placeLatestScope (e : Loaded l a) : Scoped os.profile a.b (placeLatestLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 576)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 580)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 584)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 588)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 16,8)) (.inr (g.frameWord (off := 16) (by cases os <;> decide) (by decide))))) ?_
  exact .empty


theorem placeLatest (e : Loaded l a) (h : Sweep a q k m u z s 576)
    (latest : reg s 9 = v) :
    ∃ t, Path engine os.profile a.b (placeLatestLog os.profile a.b) s t ∧
      Sampled a q k m u z v t 592 ∧ reg t 10 = ackDelay q := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+576 := act.pc
  have wr : writes os.profile a.b (cell os.profile a.b 16) 8 :=
    .inr (g.frameWord (by cases os <;> decide) (by decide))
  have r0 := at_inst576 (s := u0) e act.frame act.live p0
  let u1 := inst576 u0
  change Path engine os.profile a.b [⟨a.b.entry+576,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+580 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst580 (s := u1) e act.frame act.live p1
  let u2 := inst580 u1
  change Path engine os.profile a.b [⟨a.b.entry+580,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+584 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst584 (s := u2) e act.frame act.live p2
  let u3 := inst584 u2
  change Path engine os.profile a.b [⟨a.b.entry+584,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+588 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have choose : reg u3 10 = ackDelay q := by
    change (if ConditionHolds .EQ (AddWithCarry64 (reg s 20) (~~~(2#64)) true).2 then reg s 23 else 0) = _
    rw [act.space,act.delay]
    have ne := cmpNE q.space 2
    change (!ConditionHolds .EQ (AddWithCarry64 q.space (~~~(2#64)) true).2) = _ at ne
    unfold ackDelay
    simp at ne
    simp [ne]
  have sp3 : u3.sp = a.b.fp os.profile := act.sp
  have r3 := at_inst588 (s := u3) e act.frame act.live p3 al (act.frame.write e _ _ (by rw [sp3];exact wr))
  let u4 := inst588 u3
  change Path engine os.profile a.b [⟨a.b.entry+588,4,[(.write,u3.sp+16,8)]⟩] u3 u4 at r3
  rw [sp3] at r3
  have p4 : u4.pc = a.b.entry+592 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  obtain ⟨fr,mem⟩ := store_at e act.frame (s := u3) (t := u4) (w := v) wr (by
    change u3.mem.write64 (u3.sp+16) (reg s 9) = _
    rw [sp3,latest];rfl)
  have bank := h.bank.push g (i := 16) (w := v)
    (by cases os <;> decide) (by decide) (by unfold localSlots;split <;> simp [stageSlots,frozen,saved]) mem
  exact ⟨u4,r0.append (r1.append (r2.append (r3))),⟨⟨fr,p4,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,bank,h.batch,h.selected⟩,choose⟩

end Quic.OnAck.ARM64
