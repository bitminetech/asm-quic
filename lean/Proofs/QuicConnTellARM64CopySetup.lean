import Proofs.QuicConnTellRecord
import Proofs.QuicConnTellARM64PublishCopy
import Proofs.QuicConnTellARM64IdentitySites

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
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

variable {record : Address} {m : Bytes} {slots : List (Nat × Address)} {n : Nat}

def socketArgsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+200,4,[]⟩,
   ⟨b.entry+204,4,[]⟩,
   ⟨b.entry+208,4,[]⟩,
   ⟨b.entry+212,4,[(.write,cell p b (countSlot p),8)]⟩,
   ⟨b.entry+216,4,[]⟩]

theorem socketArgsScope (e : Loaded l a) : Scoped os.profile a.b (socketArgsLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 200)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 204)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 208)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 212)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b (countSlot os.profile),8)) (g.cellWrite (roomFit _)))) ?_
  refine Scoped.cons (g.observed (d := 216)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem socketArgs (e : Loaded l a) (act : Active a s 200)
    (ptr : reg s 20 = record) (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (fresh : CopySpace os.profile slots) :
    ∃ t, Path engine os.profile a.b (socketArgsLog os.profile a.b) s t ∧
      CopyArgs a (socketMove a.b record) 32 t ∧ reg t 20 = record ∧
      Installed os.profile a.b m (bytes t.mem) (copySlots a 32 slots) := by
  have g := e.geometry
  let u0 := s
  have p0 : u0.pc = a.b.entry+200 := act.pc
  have addr : s.sp+96 = cell os.profile a.b (countSlot os.profile) := by
    rw [act.sp];cases os <;> rfl
  have wr := g.cellWrite (roomFit os.profile)
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have can := act.frame.write e _ _ wr
  change s.mem.canWrite (cell os.profile a.b (countSlot os.profile)) 8 = true at can
  rw [← addr] at can
  have r0 := at_inst200 (s := u0) e act.frame act.live p0
  let u1 := inst200 u0
  change Path engine os.profile a.b [⟨a.b.entry+200,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+204 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst204 (s := u1) e act.frame act.live p1
  let u2 := inst204 u1
  change Path engine os.profile a.b [⟨a.b.entry+204,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+208 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst208 (s := u2) e act.frame act.live p2
  let u3 := inst208 u2
  change Path engine os.profile a.b [⟨a.b.entry+208,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+212 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst212 (s := u3) e act.frame act.live p3 al can
  let u4 := inst212 u3
  change Path engine os.profile a.b [⟨a.b.entry+212,4,[(.write,s.sp+96,8)]⟩] u3 u4 at r3
  rw [addr] at r3
  have p4 : u4.pc = a.b.entry+216 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u4) (w := BitVec.ofNat 64 32) wr
    (by rw [← addr];rfl)
  have r4 := at_inst216 (s := u4) e frame act.live p4
  let u5 := inst216 u4
  change Path engine os.profile a.b [⟨a.b.entry+216,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+220 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  exact ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨⟨frame,p5,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.vectors,act.platform⟩,
    congrArg (fun v : Address => v+48) ptr,
    congrArg (fun v : Address => v+40) act.connection,addr⟩,ptr,
    bank.push g (roomFit _) (by cases os <;> decide) fresh store⟩

def keyArgsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+232,4,[]⟩,
   ⟨b.entry+236,4,[]⟩,
   ⟨b.entry+240,4,[(.write,cell p b (countSlot p),8)]⟩,
   ⟨b.entry+244,4,[]⟩]

theorem keyArgsScope (e : Loaded l a) : Scoped os.profile a.b (keyArgsLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 232)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 236)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 240)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b (countSlot os.profile),8)) (g.cellWrite (roomFit _)))) ?_
  refine Scoped.cons (g.observed (d := 244)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem keyArgs (e : Loaded l a) (act : Active a s 232)
    (ptr : reg s 20 = record) (len : reg s 2 = (BitVec.ofNat 64 n))
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (fresh : CopySpace os.profile slots) :
    ∃ t, Path engine os.profile a.b (keyArgsLog os.profile a.b) s t ∧
      CopyArgs a (keyMove a.b record) n t ∧ reg t 20 = record ∧
      Installed os.profile a.b m (bytes t.mem) (copySlots a n slots) := by
  have g := e.geometry
  let u0 := s
  have p0 : u0.pc = a.b.entry+232 := act.pc
  have addr : s.sp+96 = cell os.profile a.b (countSlot os.profile) := by
    rw [act.sp];cases os <;> rfl
  have wr := g.cellWrite (roomFit os.profile)
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have can := act.frame.write e _ _ wr
  change s.mem.canWrite (cell os.profile a.b (countSlot os.profile)) 8 = true at can
  rw [← addr] at can
  have r0 := at_inst232 (s := u0) e act.frame act.live p0
  let u1 := inst232 u0
  change Path engine os.profile a.b [⟨a.b.entry+232,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+236 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst236 (s := u1) e act.frame act.live p1
  let u2 := inst236 u1
  change Path engine os.profile a.b [⟨a.b.entry+236,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+240 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst240 (s := u2) e act.frame act.live p2 al can
  let u3 := inst240 u2
  change Path engine os.profile a.b [⟨a.b.entry+240,4,[(.write,s.sp+96,8)]⟩] u2 u3 at r2
  rw [addr] at r2
  have p3 : u3.pc = a.b.entry+244 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u3) (w := BitVec.ofNat 64 n) wr
    (by rw [← addr,← len];rfl)
  have r3 := at_inst244 (s := u3) e frame act.live p3
  let u4 := inst244 u3
  change Path engine os.profile a.b [⟨a.b.entry+244,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+248 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  exact ⟨u4,r0.append (r1.append (r2.append (r3))),⟨⟨frame,p4,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.vectors,act.platform⟩,
    congrArg (fun v : Address => v+88) ptr,
    congrArg (fun v : Address => v+2392) act.connection,addr⟩,ptr,
    bank.push g (roomFit _) (by cases os <;> decide) fresh store⟩

end Quic.ConnTell.ARM64
