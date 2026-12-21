import Proofs.QuicConnTellX86CopySetup
import Proofs.QuicConnTellX86EndSites
import Proofs.QuicConnTellX86EndingSites
import Proofs.QuicConnTellX86ClosingSites

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}

open Quic.StreamFree.Registered (wordAt written)
variable {record v : Address} {m : Bytes} {slots : List (Nat × Address)}

def openingTagLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+174,4,[(.read,b.connection+24,8)]⟩,
   ⟨b.entry+178,4,[(.write,record+24,8)]⟩]

theorem openingTagScope (e : Loaded l a) (room : RecordRoom a.b record 216) : Scoped os.profile a.b (openingTagLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 174)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+24,8)) (.inl (g.connRead (d := 24) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 178)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+24,8)) (.inr (.inl (room.field g (i := 24) (by decide)))))) ?_
  exact .empty

theorem putOpeningTag (e : Loaded l a) (act : Active a s 174)
    (ptr : s.regs.rbp = record) (room : RecordRoom a.b record 216)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+24) = v) :
    ∃ t, Path engine os.profile a.b (openingTagLog a.b record) s t ∧
      Active a t 182 ∧ t.regs.rbp = record ∧
      Installed os.profile a.b (written m (record+24) v) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 24) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 24) (by decide)
  have wr : writes os.profile a.b (record+24) 8 := .inr (.inl field)
  let u0 := s
  have p0 : u0.rip = a.b.entry+174 := act.pc
  have loc : s.regs.rbx = a.b.connection := act.connection
  have val : s.mem.readSize .q (s.regs.rbx+24) = v := by
    have fit : (a.b.connection+24).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst174 (s := u0) e act.frame act.live p0
  let u1 := inst174 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,s.regs.rbx+24,8)]⟩] u0 u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+178 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst178 (s := u1) e act.frame act.live p1
  let u2 := inst178 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,s.regs.rbp+24,8)]⟩] u1 u2 at r1
  rw [p1,ptr] at r1
  have p2 : u2.rip = a.b.entry+182 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u2) (w := v) wr
    (by rw [← ptr,← val];rfl)
  exact ⟨u2,r0.append (r1),⟨frame,p2,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.direction,act.ambient⟩,ptr,bank.writeList g field store⟩

def roleLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+182,4,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+186,4,[]⟩,
   ⟨b.entry+190,4,[(.write,record+32,8)]⟩]

theorem roleScope (e : Loaded l a) (room : RecordRoom a.b record 216) : Scoped os.profile a.b (roleLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 182)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8)) (.inl (g.connRead (d := 16) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 186)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 190)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+32,8)) (.inr (.inl (room.field g (i := 32) (by decide)))))) ?_
  exact .empty

theorem putRole (e : Loaded l a) (act : Active a s 182)
    (ptr : s.regs.rbp = record) (room : RecordRoom a.b record 216)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+16) = v) :
    ∃ t, Path engine os.profile a.b (roleLog a.b record) s t ∧
      Active a t 194 ∧ t.regs.rbp = record ∧
      Installed os.profile a.b (written m (record+32) (v ^^^ 1)) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 16) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 32) (by decide)
  have wr : writes os.profile a.b (record+32) 8 := .inr (.inl field)
  let u0 := s
  have p0 : u0.rip = a.b.entry+182 := act.pc
  have loc : s.regs.rbx = a.b.connection := act.connection
  have val : s.mem.readSize .q (s.regs.rbx+16) = v := by
    have fit : (a.b.connection+16).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst182 (s := u0) e act.frame act.live p0
  let u1 := inst182 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,s.regs.rbx+16,8)]⟩] u0 u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+186 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst186 (s := u1) e act.frame act.live p1
  let u2 := inst186 u1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+190 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst190 (s := u2) e act.frame act.live p2
  let u3 := inst190 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,4,[(.write,s.regs.rbp+32,8)]⟩] u2 u3 at r2
  rw [p2,ptr] at r2
  have p3 : u3.rip = a.b.entry+194 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u3) (w := (v ^^^ 1)) wr
    (by rw [← ptr,← val];rfl)
  exact ⟨u3,r0.append (r1.append (r2)),⟨frame,p3,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.direction,act.ambient⟩,ptr,bank.writeList g field store⟩

def socketLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+194,4,[(.read,b.connection+32,8)]⟩,
   ⟨b.entry+198,4,[(.write,record+40,8)]⟩]

theorem socketScope (e : Loaded l a) (room : RecordRoom a.b record 216) : Scoped os.profile a.b (socketLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 194)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+32,8)) (.inl (g.connRead (d := 32) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 198)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+40,8)) (.inr (.inl (room.field g (i := 40) (by decide)))))) ?_
  exact .empty

theorem putSocket (e : Loaded l a) (act : Active a s 194)
    (ptr : s.regs.rbp = record) (room : RecordRoom a.b record 216)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+32) = v) :
    ∃ t, Path engine os.profile a.b (socketLog a.b record) s t ∧
      Active a t 202 ∧ t.regs.rbp = record ∧
      Installed os.profile a.b (written m (record+40) v) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 32) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 40) (by decide)
  have wr : writes os.profile a.b (record+40) 8 := .inr (.inl field)
  let u0 := s
  have p0 : u0.rip = a.b.entry+194 := act.pc
  have loc : s.regs.rbx = a.b.connection := act.connection
  have val : s.mem.readSize .q (s.regs.rbx+32) = v := by
    have fit : (a.b.connection+32).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst194 (s := u0) e act.frame act.live p0
  let u1 := inst194 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,s.regs.rbx+32,8)]⟩] u0 u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+198 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst198 (s := u1) e act.frame act.live p1
  let u2 := inst198 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,s.regs.rbp+40,8)]⟩] u1 u2 at r1
  rw [p1,ptr] at r1
  have p2 : u2.rip = a.b.entry+202 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u2) (w := v) wr
    (by rw [← ptr,← val];rfl)
  exact ⟨u2,r0.append (r1),⟨frame,p2,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.direction,act.ambient⟩,ptr,bank.writeList g field store⟩

def keySizeLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+230,7,[(.read,b.connection+2384,8)]⟩,
   ⟨b.entry+237,4,[(.write,record+80,8)]⟩]

theorem keySizeScope (e : Loaded l a) (room : RecordRoom a.b record 216) : Scoped os.profile a.b (keySizeLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 230)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2384,8)) (.inl (g.connRead (d := 2384) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 237)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+80,8)) (.inr (.inl (room.field g (i := 80) (by decide)))))) ?_
  exact .empty

theorem putKeySize (e : Loaded l a) (act : Active a s 230)
    (ptr : s.regs.rbp = record) (room : RecordRoom a.b record 216)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+2384) = v) :
    ∃ t, Path engine os.profile a.b (keySizeLog a.b record) s t ∧
      Active a t 241 ∧ t.regs.rbp = record ∧ t.regs.rdx = v ∧
      Installed os.profile a.b (written m (record+80) v) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 2384) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 80) (by decide)
  have wr : writes os.profile a.b (record+80) 8 := .inr (.inl field)
  let u0 := s
  have p0 : u0.rip = a.b.entry+230 := act.pc
  have loc : s.regs.rbx = a.b.connection := act.connection
  have val : s.mem.readSize .q (s.regs.rbx+2384) = v := by
    have fit : (a.b.connection+2384).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst230 (s := u0) e act.frame act.live p0
  let u1 := inst230 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,7,[(.read,s.regs.rbx+2384,8)]⟩] u0 u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+237 := by
    change u0.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst237 (s := u1) e act.frame act.live p1
  let u2 := inst237 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,s.regs.rbp+80,8)]⟩] u1 u2 at r1
  rw [p1,ptr] at r1
  have p2 : u2.rip = a.b.entry+241 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u2) (w := v) wr
    (by rw [← ptr,← val];rfl)
  exact ⟨u2,r0.append (r1),⟨frame,p2,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.direction,act.ambient⟩,ptr,val,bank.writeList g field store⟩

def failureTagLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+534,4,[(.read,b.connection+24,8)]⟩,
   ⟨b.entry+538,4,[(.write,record+24,8)]⟩]

theorem failureTagScope (e : Loaded l a) (room : RecordRoom a.b record 48) : Scoped os.profile a.b (failureTagLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 534)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+24,8)) (.inl (g.connRead (d := 24) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 538)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+24,8)) (.inr (.inl (room.field g (i := 24) (by decide)))))) ?_
  exact .empty

theorem putFailureTag (e : Loaded l a) (act : Active a s 534)
    (ptr : s.regs.rbp = record) (room : RecordRoom a.b record 48)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+24) = v) :
    ∃ t, Path engine os.profile a.b (failureTagLog a.b record) s t ∧
      Active a t 542 ∧ t.regs.rbp = record ∧
      Installed os.profile a.b (written m (record+24) v) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 24) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 24) (by decide)
  have wr : writes os.profile a.b (record+24) 8 := .inr (.inl field)
  let u0 := s
  have p0 : u0.rip = a.b.entry+534 := act.pc
  have loc : s.regs.rbx = a.b.connection := act.connection
  have val : s.mem.readSize .q (s.regs.rbx+24) = v := by
    have fit : (a.b.connection+24).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst534 (s := u0) e act.frame act.live p0
  let u1 := inst534 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,s.regs.rbx+24,8)]⟩] u0 u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+538 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst538 (s := u1) e act.frame act.live p1
  let u2 := inst538 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,s.regs.rbp+24,8)]⟩] u1 u2 at r1
  rw [p1,ptr] at r1
  have p2 : u2.rip = a.b.entry+542 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u2) (w := v) wr
    (by rw [← ptr,← val];rfl)
  exact ⟨u2,r0.append (r1),⟨frame,p2,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.direction,act.ambient⟩,ptr,bank.writeList g field store⟩

def closingTagLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+640,4,[(.read,b.connection+24,8)]⟩,
   ⟨b.entry+644,4,[(.write,record+24,8)]⟩]

theorem closingTagScope (e : Loaded l a) (room : RecordRoom a.b record 48) : Scoped os.profile a.b (closingTagLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 640)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+24,8)) (.inl (g.connRead (d := 24) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 644)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+24,8)) (.inr (.inl (room.field g (i := 24) (by decide)))))) ?_
  exact .empty

theorem putClosingTag (e : Loaded l a) (act : Active a s 640)
    (ptr : s.regs.rbp = record) (room : RecordRoom a.b record 48)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+24) = v) :
    ∃ t, Path engine os.profile a.b (closingTagLog a.b record) s t ∧
      Active a t 648 ∧ t.regs.rbp = record ∧
      Installed os.profile a.b (written m (record+24) v) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 24) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 24) (by decide)
  have wr : writes os.profile a.b (record+24) 8 := .inr (.inl field)
  let u0 := s
  have p0 : u0.rip = a.b.entry+640 := act.pc
  have loc : s.regs.rbx = a.b.connection := act.connection
  have val : s.mem.readSize .q (s.regs.rbx+24) = v := by
    have fit : (a.b.connection+24).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst640 (s := u0) e act.frame act.live p0
  let u1 := inst640 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,s.regs.rbx+24,8)]⟩] u0 u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+644 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst644 (s := u1) e act.frame act.live p1
  let u2 := inst644 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,s.regs.rbp+24,8)]⟩] u1 u2 at r1
  rw [p1,ptr] at r1
  have p2 : u2.rip = a.b.entry+648 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u2) (w := v) wr
    (by rw [← ptr,← val];rfl)
  exact ⟨u2,r0.append (r1),⟨frame,p2,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.direction,act.ambient⟩,ptr,bank.writeList g field store⟩

def reasonLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+648,4,[(.read,b.connection+88,8)]⟩,
   ⟨b.entry+652,4,[(.write,record+32,8)]⟩]

theorem reasonScope (e : Loaded l a) (room : RecordRoom a.b record 48) : Scoped os.profile a.b (reasonLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 648)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+88,8)) (.inl (g.connRead (d := 88) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 652)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+32,8)) (.inr (.inl (room.field g (i := 32) (by decide)))))) ?_
  exact .empty

theorem putReason (e : Loaded l a) (act : Active a s 648)
    (ptr : s.regs.rbp = record) (room : RecordRoom a.b record 48)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+88) = v) :
    ∃ t, Path engine os.profile a.b (reasonLog a.b record) s t ∧
      Active a t 656 ∧ t.regs.rbp = record ∧
      Installed os.profile a.b (written m (record+32) v) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 88) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 32) (by decide)
  have wr : writes os.profile a.b (record+32) 8 := .inr (.inl field)
  let u0 := s
  have p0 : u0.rip = a.b.entry+648 := act.pc
  have loc : s.regs.rbx = a.b.connection := act.connection
  have val : s.mem.readSize .q (s.regs.rbx+88) = v := by
    have fit : (a.b.connection+88).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst648 (s := u0) e act.frame act.live p0
  let u1 := inst648 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,s.regs.rbx+88,8)]⟩] u0 u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+652 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst652 (s := u1) e act.frame act.live p1
  let u2 := inst652 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,s.regs.rbp+32,8)]⟩] u1 u2 at r1
  rw [p1,ptr] at r1
  have p2 : u2.rip = a.b.entry+656 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u2) (w := v) wr
    (by rw [← ptr,← val];rfl)
  exact ⟨u2,r0.append (r1),⟨frame,p2,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.direction,act.ambient⟩,ptr,bank.writeList g field store⟩

def errorLog (b : Buffers) (record : Address) : List Event :=
  [⟨b.entry+656,4,[(.read,b.connection+80,8)]⟩,
   ⟨b.entry+660,4,[(.write,record+40,8)]⟩]

theorem errorScope (e : Loaded l a) (room : RecordRoom a.b record 48) : Scoped os.profile a.b (errorLog a.b record) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 656)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+80,8)) (.inl (g.connRead (d := 80) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 660)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,record+40,8)) (.inr (.inl (room.field g (i := 40) (by decide)))))) ?_
  exact .empty

theorem putError (e : Loaded l a) (act : Active a s 656)
    (ptr : s.regs.rbp = record) (room : RecordRoom a.b record 48)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+80) = v) :
    ∃ t, Path engine os.profile a.b (errorLog a.b record) s t ∧
      Active a t 664 ∧ t.regs.rbp = record ∧
      Installed os.profile a.b (written m (record+40) v) (bytes t.mem) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 80) (n := 8) (by decide) (by decide)
  have field := room.field g (i := 40) (by decide)
  have wr : writes os.profile a.b (record+40) 8 := .inr (.inl field)
  let u0 := s
  have p0 : u0.rip = a.b.entry+656 := act.pc
  have loc : s.regs.rbx = a.b.connection := act.connection
  have val : s.mem.readSize .q (s.regs.rbx+80) = v := by
    have fit : (a.b.connection+80).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst656 (s := u0) e act.frame act.live p0
  let u1 := inst656 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,s.regs.rbx+80,8)]⟩] u0 u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+660 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst660 (s := u1) e act.frame act.live p1
  let u2 := inst660 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,s.regs.rbp+40,8)]⟩] u1 u2 at r1
  rw [p1,ptr] at r1
  have p2 : u2.rip = a.b.entry+664 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,store⟩ := store_at e (s := s) act.frame (t := u2) (w := v) wr
    (by rw [← ptr,← val];rfl)
  exact ⟨u2,r0.append (r1),⟨frame,p2,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.direction,act.ambient⟩,ptr,bank.writeList g field store⟩

end Quic.ConnTell.X86_64
