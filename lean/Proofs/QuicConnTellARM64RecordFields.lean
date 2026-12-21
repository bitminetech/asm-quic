import Proofs.QuicConnTellARM64CopySetup
import Proofs.QuicConnTellARM64EndSites
import Proofs.QuicConnTellARM64EndingSites
import Proofs.QuicConnTellARM64ClosingSites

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
variable {record v : Address} {m : Bytes} {slots : List (Nat × Address)}

def openingTagLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+172,4,[(.read,b.connection+24,8)]⟩,
   ⟨b.entry+176,4,[(.write,record+24,8)]⟩]

theorem openingTagScope (e : Loaded l a) (room : RecordRoom a.b record 216) : Scoped os.profile a.b (openingTagLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 172)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+24,8)) (.inl (g.connRead (d := 24) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 176)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+24,8)) (.inr (.inl (room.field g (i := 24) (by decide)))))) ?_
  exact .empty

theorem putOpeningTag (e : Loaded l a) (act : Active a s 172)
    (ptr : reg s 20 = record) (room : RecordRoom a.b record 216)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+24) = v) :
    ∃ t, Path engine os.profile a.b (openingTagLog a.b record) s t ∧
      Active a t 180 ∧ reg t 20 = record ∧
      Installed os.profile a.b (written m (record+24) v) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 24) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 24) (by decide)
  have wr : writes os.profile a.b (record+24) 8 := .inr (.inl field)
  let u0 := s
  have p0 : u0.pc = a.b.entry+172 := act.pc
  have loc : reg s 19 = a.b.connection := act.connection
  have val : s.mem.read64 (reg s 19+24) = v := by
    have fit : (a.b.connection+24).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have can := act.frame.write e _ _ wr
  rw [← ptr] at can
  have rd : s.mem.canRead (reg s 19+24) 8 = true := by
    rw [loc];exact act.frame.read e _ _ (.inl hit)
  have r0 := at_inst172 (s := u0) e act.frame act.live p0 rd
  let u1 := inst172 u0
  change Path engine os.profile a.b [⟨a.b.entry+172,4,[(.read,reg s 19+24,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+176 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst176 (s := u1) e act.frame act.live p1 can
  let u2 := inst176 u1
  change Path engine os.profile a.b [⟨a.b.entry+176,4,[(.write,reg s 20+24,8)]⟩] u1 u2 at r1
  rw [ptr] at r1
  have p2 : u2.pc = a.b.entry+180 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u2) (w := v) wr
    (by rw [← ptr,← val];rfl)
  exact ⟨u2,r0.append (r1),⟨frame,p2,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.vectors,act.platform⟩,ptr,bank.writeList g field store⟩

def roleLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+180,4,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+184,4,[]⟩,
   ⟨b.entry+188,4,[(.write,record+32,8)]⟩]

theorem roleScope (e : Loaded l a) (room : RecordRoom a.b record 216) : Scoped os.profile a.b (roleLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 180)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8)) (.inl (g.connRead (d := 16) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 184)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 188)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+32,8)) (.inr (.inl (room.field g (i := 32) (by decide)))))) ?_
  exact .empty

theorem putRole (e : Loaded l a) (act : Active a s 180)
    (ptr : reg s 20 = record) (room : RecordRoom a.b record 216)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+16) = v) :
    ∃ t, Path engine os.profile a.b (roleLog a.b record) s t ∧
      Active a t 192 ∧ reg t 20 = record ∧
      Installed os.profile a.b (written m (record+32) (v ^^^ 1)) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 16) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 32) (by decide)
  have wr : writes os.profile a.b (record+32) 8 := .inr (.inl field)
  let u0 := s
  have p0 : u0.pc = a.b.entry+180 := act.pc
  have loc : reg s 19 = a.b.connection := act.connection
  have val : s.mem.read64 (reg s 19+16) = v := by
    have fit : (a.b.connection+16).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have can := act.frame.write e _ _ wr
  rw [← ptr] at can
  have rd : s.mem.canRead (reg s 19+16) 8 = true := by
    rw [loc];exact act.frame.read e _ _ (.inl hit)
  have r0 := at_inst180 (s := u0) e act.frame act.live p0 rd
  let u1 := inst180 u0
  change Path engine os.profile a.b [⟨a.b.entry+180,4,[(.read,reg s 19+16,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+184 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst184 (s := u1) e act.frame act.live p1
  let u2 := inst184 u1
  change Path engine os.profile a.b [⟨a.b.entry+184,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+188 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst188 (s := u2) e act.frame act.live p2 can
  let u3 := inst188 u2
  change Path engine os.profile a.b [⟨a.b.entry+188,4,[(.write,reg s 20+32,8)]⟩] u2 u3 at r2
  rw [ptr] at r2
  have p3 : u3.pc = a.b.entry+192 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u3) (w := (v ^^^ 1)) wr
    (by rw [← ptr,← val];rfl)
  exact ⟨u3,r0.append (r1.append (r2)),⟨frame,p3,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.vectors,act.platform⟩,ptr,bank.writeList g field store⟩

def socketLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+192,4,[(.read,b.connection+32,8)]⟩,
   ⟨b.entry+196,4,[(.write,record+40,8)]⟩]

theorem socketScope (e : Loaded l a) (room : RecordRoom a.b record 216) : Scoped os.profile a.b (socketLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 192)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+32,8)) (.inl (g.connRead (d := 32) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 196)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+40,8)) (.inr (.inl (room.field g (i := 40) (by decide)))))) ?_
  exact .empty

theorem putSocket (e : Loaded l a) (act : Active a s 192)
    (ptr : reg s 20 = record) (room : RecordRoom a.b record 216)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+32) = v) :
    ∃ t, Path engine os.profile a.b (socketLog a.b record) s t ∧
      Active a t 200 ∧ reg t 20 = record ∧
      Installed os.profile a.b (written m (record+40) v) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 32) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 40) (by decide)
  have wr : writes os.profile a.b (record+40) 8 := .inr (.inl field)
  let u0 := s
  have p0 : u0.pc = a.b.entry+192 := act.pc
  have loc : reg s 19 = a.b.connection := act.connection
  have val : s.mem.read64 (reg s 19+32) = v := by
    have fit : (a.b.connection+32).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have can := act.frame.write e _ _ wr
  rw [← ptr] at can
  have rd : s.mem.canRead (reg s 19+32) 8 = true := by
    rw [loc];exact act.frame.read e _ _ (.inl hit)
  have r0 := at_inst192 (s := u0) e act.frame act.live p0 rd
  let u1 := inst192 u0
  change Path engine os.profile a.b [⟨a.b.entry+192,4,[(.read,reg s 19+32,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+196 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst196 (s := u1) e act.frame act.live p1 can
  let u2 := inst196 u1
  change Path engine os.profile a.b [⟨a.b.entry+196,4,[(.write,reg s 20+40,8)]⟩] u1 u2 at r1
  rw [ptr] at r1
  have p2 : u2.pc = a.b.entry+200 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u2) (w := v) wr
    (by rw [← ptr,← val];rfl)
  exact ⟨u2,r0.append (r1),⟨frame,p2,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.vectors,act.platform⟩,ptr,bank.writeList g field store⟩

def keySizeLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+224,4,[(.read,b.connection+2384,8)]⟩,
   ⟨b.entry+228,4,[(.write,record+80,8)]⟩]

theorem keySizeScope (e : Loaded l a) (room : RecordRoom a.b record 216) : Scoped os.profile a.b (keySizeLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 224)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2384,8)) (.inl (g.connRead (d := 2384) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 228)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+80,8)) (.inr (.inl (room.field g (i := 80) (by decide)))))) ?_
  exact .empty

theorem putKeySize (e : Loaded l a) (act : Active a s 224)
    (ptr : reg s 20 = record) (room : RecordRoom a.b record 216)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+2384) = v) :
    ∃ t, Path engine os.profile a.b (keySizeLog a.b record) s t ∧
      Active a t 232 ∧ reg t 20 = record ∧ reg t 2 = v ∧
      Installed os.profile a.b (written m (record+80) v) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 2384) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 80) (by decide)
  have wr : writes os.profile a.b (record+80) 8 := .inr (.inl field)
  let u0 := s
  have p0 : u0.pc = a.b.entry+224 := act.pc
  have loc : reg s 19 = a.b.connection := act.connection
  have val : s.mem.read64 (reg s 19+2384) = v := by
    have fit : (a.b.connection+2384).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have can := act.frame.write e _ _ wr
  rw [← ptr] at can
  have rd : s.mem.canRead (reg s 19+2384) 8 = true := by
    rw [loc];exact act.frame.read e _ _ (.inl hit)
  have r0 := at_inst224 (s := u0) e act.frame act.live p0 rd
  let u1 := inst224 u0
  change Path engine os.profile a.b [⟨a.b.entry+224,4,[(.read,reg s 19+2384,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+228 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst228 (s := u1) e act.frame act.live p1 can
  let u2 := inst228 u1
  change Path engine os.profile a.b [⟨a.b.entry+228,4,[(.write,reg s 20+80,8)]⟩] u1 u2 at r1
  rw [ptr] at r1
  have p2 : u2.pc = a.b.entry+232 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u2) (w := v) wr
    (by rw [← ptr,← val];rfl)
  exact ⟨u2,r0.append (r1),⟨frame,p2,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.vectors,act.platform⟩,ptr,val,bank.writeList g field store⟩

def failureTagLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+496,4,[(.read,b.connection+24,8)]⟩,
   ⟨b.entry+500,4,[(.write,record+24,8)]⟩]

theorem failureTagScope (e : Loaded l a) (room : RecordRoom a.b record 48) : Scoped os.profile a.b (failureTagLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 496)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+24,8)) (.inl (g.connRead (d := 24) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 500)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+24,8)) (.inr (.inl (room.field g (i := 24) (by decide)))))) ?_
  exact .empty

theorem putFailureTag (e : Loaded l a) (act : Active a s 496)
    (ptr : reg s 20 = record) (room : RecordRoom a.b record 48)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+24) = v) :
    ∃ t, Path engine os.profile a.b (failureTagLog a.b record) s t ∧
      Active a t 504 ∧ reg t 20 = record ∧
      Installed os.profile a.b (written m (record+24) v) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 24) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 24) (by decide)
  have wr : writes os.profile a.b (record+24) 8 := .inr (.inl field)
  let u0 := s
  have p0 : u0.pc = a.b.entry+496 := act.pc
  have loc : reg s 19 = a.b.connection := act.connection
  have val : s.mem.read64 (reg s 19+24) = v := by
    have fit : (a.b.connection+24).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have can := act.frame.write e _ _ wr
  rw [← ptr] at can
  have rd : s.mem.canRead (reg s 19+24) 8 = true := by
    rw [loc];exact act.frame.read e _ _ (.inl hit)
  have r0 := at_inst496 (s := u0) e act.frame act.live p0 rd
  let u1 := inst496 u0
  change Path engine os.profile a.b [⟨a.b.entry+496,4,[(.read,reg s 19+24,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+500 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst500 (s := u1) e act.frame act.live p1 can
  let u2 := inst500 u1
  change Path engine os.profile a.b [⟨a.b.entry+500,4,[(.write,reg s 20+24,8)]⟩] u1 u2 at r1
  rw [ptr] at r1
  have p2 : u2.pc = a.b.entry+504 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u2) (w := v) wr
    (by rw [← ptr,← val];rfl)
  exact ⟨u2,r0.append (r1),⟨frame,p2,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.vectors,act.platform⟩,ptr,bank.writeList g field store⟩

def closingTagLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+600,4,[(.read,b.connection+24,8)]⟩,
   ⟨b.entry+604,4,[(.write,record+24,8)]⟩]

theorem closingTagScope (e : Loaded l a) (room : RecordRoom a.b record 48) : Scoped os.profile a.b (closingTagLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 600)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+24,8)) (.inl (g.connRead (d := 24) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 604)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+24,8)) (.inr (.inl (room.field g (i := 24) (by decide)))))) ?_
  exact .empty

theorem putClosingTag (e : Loaded l a) (act : Active a s 600)
    (ptr : reg s 20 = record) (room : RecordRoom a.b record 48)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+24) = v) :
    ∃ t, Path engine os.profile a.b (closingTagLog a.b record) s t ∧
      Active a t 608 ∧ reg t 20 = record ∧
      Installed os.profile a.b (written m (record+24) v) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 24) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 24) (by decide)
  have wr : writes os.profile a.b (record+24) 8 := .inr (.inl field)
  let u0 := s
  have p0 : u0.pc = a.b.entry+600 := act.pc
  have loc : reg s 19 = a.b.connection := act.connection
  have val : s.mem.read64 (reg s 19+24) = v := by
    have fit : (a.b.connection+24).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have can := act.frame.write e _ _ wr
  rw [← ptr] at can
  have rd : s.mem.canRead (reg s 19+24) 8 = true := by
    rw [loc];exact act.frame.read e _ _ (.inl hit)
  have r0 := at_inst600 (s := u0) e act.frame act.live p0 rd
  let u1 := inst600 u0
  change Path engine os.profile a.b [⟨a.b.entry+600,4,[(.read,reg s 19+24,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+604 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst604 (s := u1) e act.frame act.live p1 can
  let u2 := inst604 u1
  change Path engine os.profile a.b [⟨a.b.entry+604,4,[(.write,reg s 20+24,8)]⟩] u1 u2 at r1
  rw [ptr] at r1
  have p2 : u2.pc = a.b.entry+608 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u2) (w := v) wr
    (by rw [← ptr,← val];rfl)
  exact ⟨u2,r0.append (r1),⟨frame,p2,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.vectors,act.platform⟩,ptr,bank.writeList g field store⟩

def reasonLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+608,4,[(.read,b.connection+88,8)]⟩,
   ⟨b.entry+612,4,[(.write,record+32,8)]⟩]

theorem reasonScope (e : Loaded l a) (room : RecordRoom a.b record 48) : Scoped os.profile a.b (reasonLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 608)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+88,8)) (.inl (g.connRead (d := 88) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 612)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+32,8)) (.inr (.inl (room.field g (i := 32) (by decide)))))) ?_
  exact .empty

theorem putReason (e : Loaded l a) (act : Active a s 608)
    (ptr : reg s 20 = record) (room : RecordRoom a.b record 48)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+88) = v) :
    ∃ t, Path engine os.profile a.b (reasonLog a.b record) s t ∧
      Active a t 616 ∧ reg t 20 = record ∧
      Installed os.profile a.b (written m (record+32) v) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 88) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 32) (by decide)
  have wr : writes os.profile a.b (record+32) 8 := .inr (.inl field)
  let u0 := s
  have p0 : u0.pc = a.b.entry+608 := act.pc
  have loc : reg s 19 = a.b.connection := act.connection
  have val : s.mem.read64 (reg s 19+88) = v := by
    have fit : (a.b.connection+88).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have can := act.frame.write e _ _ wr
  rw [← ptr] at can
  have rd : s.mem.canRead (reg s 19+88) 8 = true := by
    rw [loc];exact act.frame.read e _ _ (.inl hit)
  have r0 := at_inst608 (s := u0) e act.frame act.live p0 rd
  let u1 := inst608 u0
  change Path engine os.profile a.b [⟨a.b.entry+608,4,[(.read,reg s 19+88,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+612 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst612 (s := u1) e act.frame act.live p1 can
  let u2 := inst612 u1
  change Path engine os.profile a.b [⟨a.b.entry+612,4,[(.write,reg s 20+32,8)]⟩] u1 u2 at r1
  rw [ptr] at r1
  have p2 : u2.pc = a.b.entry+616 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u2) (w := v) wr
    (by rw [← ptr,← val];rfl)
  exact ⟨u2,r0.append (r1),⟨frame,p2,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.vectors,act.platform⟩,ptr,bank.writeList g field store⟩

def errorLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+616,4,[(.read,b.connection+80,8)]⟩,
   ⟨b.entry+620,4,[(.write,record+40,8)]⟩]

theorem errorScope (e : Loaded l a) (room : RecordRoom a.b record 48) : Scoped os.profile a.b (errorLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 616)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+80,8)) (.inl (g.connRead (d := 80) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 620)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+40,8)) (.inr (.inl (room.field g (i := 40) (by decide)))))) ?_
  exact .empty

theorem putError (e : Loaded l a) (act : Active a s 616)
    (ptr : reg s 20 = record) (room : RecordRoom a.b record 48)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+80) = v) :
    ∃ t, Path engine os.profile a.b (errorLog a.b record) s t ∧
      Active a t 624 ∧ reg t 20 = record ∧
      Installed os.profile a.b (written m (record+40) v) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 80) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 40) (by decide)
  have wr : writes os.profile a.b (record+40) 8 := .inr (.inl field)
  let u0 := s
  have p0 : u0.pc = a.b.entry+616 := act.pc
  have loc : reg s 19 = a.b.connection := act.connection
  have val : s.mem.read64 (reg s 19+80) = v := by
    have fit : (a.b.connection+80).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have can := act.frame.write e _ _ wr
  rw [← ptr] at can
  have rd : s.mem.canRead (reg s 19+80) 8 = true := by
    rw [loc];exact act.frame.read e _ _ (.inl hit)
  have r0 := at_inst616 (s := u0) e act.frame act.live p0 rd
  let u1 := inst616 u0
  change Path engine os.profile a.b [⟨a.b.entry+616,4,[(.read,reg s 19+80,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+620 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst620 (s := u1) e act.frame act.live p1 can
  let u2 := inst620 u1
  change Path engine os.profile a.b [⟨a.b.entry+620,4,[(.write,reg s 20+40,8)]⟩] u1 u2 at r1
  rw [ptr] at r1
  have p2 : u2.pc = a.b.entry+624 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u2) (w := v) wr
    (by rw [← ptr,← val];rfl)
  exact ⟨u2,r0.append (r1),⟨frame,p2,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.vectors,act.platform⟩,ptr,bank.writeList g field store⟩

end Quic.ConnTell.ARM64
