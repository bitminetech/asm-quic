import Proofs.QuicConnTellDetails
import Proofs.QuicConnTellARM64RecordFields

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

open Quic.StreamFree.Registered (wordAt written)
variable {v : Address} {m : Bytes} {slots : List (Nat × Address)}

def announcedLog (b : Buffers) : List Event :=
  [⟨b.entry+252,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+256,4,[]⟩,
   ⟨b.entry+260,4,[]⟩,
   ⟨b.entry+264,4,[(.write,b.connection+72,8)]⟩]

theorem announcedScope (e : Loaded l a) : Scoped os.profile a.b (announcedLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 252)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (.inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 256)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 260)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 264)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.connection+72,8)) (.inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  exact .empty

theorem announcedStep (e : Loaded l a) (act : Active a s 252)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+72) = v) :
    ∃ t, Path engine os.profile a.b (announcedLog a.b) s t ∧
      Active a t 268 ∧
      Installed os.profile a.b (written m (a.b.connection+72) ((v ||| 1) &&& ~~~2)) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 72) (n := 8) (by decide) (by decide)
  have wr : writes os.profile a.b (a.b.connection+72) 8 := .inl hit
  let u0 := s
  have p0 : u0.pc = a.b.entry+252 := act.pc
  have loc : reg s 19 = a.b.connection := act.connection
  have val : s.mem.read64 (reg s 19+72) = v := by
    have fit : (a.b.connection+72).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have can := act.frame.write e _ _ wr
  rw [← loc] at can
  have rd : s.mem.canRead (reg s 19+72) 8 = true := by
    rw [loc];exact act.frame.read e _ _ (.inl hit)
  have r0 := at_inst252 (s := u0) e act.frame act.live p0 rd
  let u1 := inst252 u0
  change Path engine os.profile a.b [⟨a.b.entry+252,4,[(.read,reg s 19+72,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+256 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst256 (s := u1) e act.frame act.live p1
  let u2 := inst256 u1
  change Path engine os.profile a.b [⟨a.b.entry+256,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+260 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst260 (s := u2) e act.frame act.live p2
  let u3 := inst260 u2
  change Path engine os.profile a.b [⟨a.b.entry+260,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+264 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst264 (s := u3) e act.frame act.live p3 can
  let u4 := inst264 u3
  change Path engine os.profile a.b [⟨a.b.entry+264,4,[(.write,reg s 19+72,8)]⟩] u3 u4 at r3
  rw [loc] at r3
  have p4 : u4.pc = a.b.entry+268 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u4) (w := ((v ||| 1) &&& ~~~2)) wr
    (by rw [← loc,← val];rfl)
  exact ⟨u4,r0.append (r1.append (r2.append (r3))),⟨frame,p4,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.vectors,act.platform⟩,bank.updateFlags g store⟩

def goneLog (b : Buffers) : List Event :=
  [⟨b.entry+624,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+628,4,[]⟩,
   ⟨b.entry+632,4,[(.write,b.connection+72,8)]⟩]

theorem goneScope (e : Loaded l a) : Scoped os.profile a.b (goneLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 624)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (.inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 628)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 632)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.connection+72,8)) (.inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  exact .empty

theorem goneStep (e : Loaded l a) (act : Active a s 624)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+72) = v) :
    ∃ t, Path engine os.profile a.b (goneLog a.b) s t ∧
      Active a t 636 ∧
      Installed os.profile a.b (written m (a.b.connection+72) (v &&& ~~~4)) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 72) (n := 8) (by decide) (by decide)
  have wr : writes os.profile a.b (a.b.connection+72) 8 := .inl hit
  let u0 := s
  have p0 : u0.pc = a.b.entry+624 := act.pc
  have loc : reg s 19 = a.b.connection := act.connection
  have val : s.mem.read64 (reg s 19+72) = v := by
    have fit : (a.b.connection+72).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have can := act.frame.write e _ _ wr
  rw [← loc] at can
  have rd : s.mem.canRead (reg s 19+72) 8 = true := by
    rw [loc];exact act.frame.read e _ _ (.inl hit)
  have r0 := at_inst624 (s := u0) e act.frame act.live p0 rd
  let u1 := inst624 u0
  change Path engine os.profile a.b [⟨a.b.entry+624,4,[(.read,reg s 19+72,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+628 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst628 (s := u1) e act.frame act.live p1
  let u2 := inst628 u1
  change Path engine os.profile a.b [⟨a.b.entry+628,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+632 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst632 (s := u2) e act.frame act.live p2 can
  let u3 := inst632 u2
  change Path engine os.profile a.b [⟨a.b.entry+632,4,[(.write,reg s 19+72,8)]⟩] u2 u3 at r2
  rw [loc] at r2
  have p3 : u3.pc = a.b.entry+636 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u3) (w := (v &&& ~~~4)) wr
    (by rw [← loc,← val];rfl)
  exact ⟨u3,r0.append (r1.append (r2)),⟨frame,p3,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.vectors,act.platform⟩,bank.updateFlags g store⟩

end Quic.ConnTell.ARM64
