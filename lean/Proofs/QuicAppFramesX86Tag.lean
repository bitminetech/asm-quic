import Proofs.QuicAppFramesRecordArea
import Expected.QuicAppFramesVarint
import Proofs.QuicAppFramesX86TagSites

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)


open Quic.StreamFrame.Registered (ByteWrite Placed)
variable {n : Nat} {m : Bytes}

def tagDoneLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+129,5,[(.write,b.atByte n,1)]⟩,
   ⟨b.entry+134,3,[]⟩]

theorem tagDone (e : Loaded l a) (h : Active a s 129 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine os.profile a.b (tagDoneLog a.b n) s t ∧ Active a t 137 (n+1) ∧
      ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 30 ∧
      Scoped os.profile a.b (tagDoneLog a.b n) := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.rip = a.b.entry+129 := h.pc
  let u := inst129 s
  have r0 := at_inst129 (s := s) e h.frame h.live p0
  have p1 : u.rip = a.b.entry+134 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have store : u.mem = s.mem.write (a.b.atByte n) 30 := by rw [← h.cursor];rfl
  have frame : Framed a u := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  let t := inst134 u
  have r1 := at_inst134 (s := u) e frame h.live p1
  have p2 : t.rip = a.b.entry+137 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have wrote : ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 30 := by
    change ByteWrite _ (bytes u.mem) _ _
    rw [store];exact byteWrite _ _ _
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.live,h.direction,h.ambient⟩,wrote,?_⟩
  · simpa [tagDoneLog,observe,Ea.addr,Ea.offset,Regs.get,p0,p1,h.cursor] using r0.append r1
  · change s.regs.r12 + 1 = _
    rw [h.cursor,atByte_next]
  refine Scoped.cons (g.observed (d := 129)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 134)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def tagRetireLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+372,5,[(.write,b.atByte n,1)]⟩,
   ⟨b.entry+377,3,[]⟩]

theorem tagRetire (e : Loaded l a) (h : Active a s 372 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine os.profile a.b (tagRetireLog a.b n) s t ∧ Active a t 380 (n+1) ∧
      ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 25 ∧
      Scoped os.profile a.b (tagRetireLog a.b n) := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.rip = a.b.entry+372 := h.pc
  let u := inst372 s
  have r0 := at_inst372 (s := s) e h.frame h.live p0
  have p1 : u.rip = a.b.entry+377 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have store : u.mem = s.mem.write (a.b.atByte n) 25 := by rw [← h.cursor];rfl
  have frame : Framed a u := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  let t := inst377 u
  have r1 := at_inst377 (s := u) e frame h.live p1
  have p2 : t.rip = a.b.entry+380 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have wrote : ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 25 := by
    change ByteWrite _ (bytes u.mem) _ _
    rw [store];exact byteWrite _ _ _
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.live,h.direction,h.ambient⟩,wrote,?_⟩
  · simpa [tagRetireLog,observe,Ea.addr,Ea.offset,Regs.get,p0,p1,h.cursor] using r0.append r1
  · change s.regs.r12 + 1 = _
    rw [h.cursor,atByte_next]
  refine Scoped.cons (g.observed (d := 372)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 377)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def tagDataLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+561,5,[(.write,b.atByte n,1)]⟩,
   ⟨b.entry+566,3,[]⟩]

theorem tagData (e : Loaded l a) (h : Active a s 561 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine os.profile a.b (tagDataLog a.b n) s t ∧ Active a t 569 (n+1) ∧
      ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 16 ∧
      Scoped os.profile a.b (tagDataLog a.b n) := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.rip = a.b.entry+561 := h.pc
  let u := inst561 s
  have r0 := at_inst561 (s := s) e h.frame h.live p0
  have p1 : u.rip = a.b.entry+566 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have store : u.mem = s.mem.write (a.b.atByte n) 16 := by rw [← h.cursor];rfl
  have frame : Framed a u := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  let t := inst566 u
  have r1 := at_inst566 (s := u) e frame h.live p1
  have p2 : t.rip = a.b.entry+569 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have wrote : ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 16 := by
    change ByteWrite _ (bytes u.mem) _ _
    rw [store];exact byteWrite _ _ _
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.live,h.direction,h.ambient⟩,wrote,?_⟩
  · simpa [tagDataLog,observe,Ea.addr,Ea.offset,Regs.get,p0,p1,h.cursor] using r0.append r1
  · change s.regs.r12 + 1 = _
    rw [h.cursor,atByte_next]
  refine Scoped.cons (g.observed (d := 561)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 566)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def tagStreamsLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+746,5,[(.write,b.atByte n,1)]⟩,
   ⟨b.entry+751,3,[]⟩]

theorem tagStreams (e : Loaded l a) (h : Active a s 746 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine os.profile a.b (tagStreamsLog a.b n) s t ∧ Active a t 754 (n+1) ∧
      ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 18 ∧
      Scoped os.profile a.b (tagStreamsLog a.b n) := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.rip = a.b.entry+746 := h.pc
  let u := inst746 s
  have r0 := at_inst746 (s := s) e h.frame h.live p0
  have p1 : u.rip = a.b.entry+751 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have store : u.mem = s.mem.write (a.b.atByte n) 18 := by rw [← h.cursor];rfl
  have frame : Framed a u := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  let t := inst751 u
  have r1 := at_inst751 (s := u) e frame h.live p1
  have p2 : t.rip = a.b.entry+754 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have wrote : ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 18 := by
    change ByteWrite _ (bytes u.mem) _ _
    rw [store];exact byteWrite _ _ _
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.live,h.direction,h.ambient⟩,wrote,?_⟩
  · simpa [tagStreamsLog,observe,Ea.addr,Ea.offset,Regs.get,p0,p1,h.cursor] using r0.append r1
  · change s.regs.r12 + 1 = _
    rw [h.cursor,atByte_next]
  refine Scoped.cons (g.observed (d := 746)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 751)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def tagLog (b : Buffers) (n : Nat) : Recorded → List Event
  | .done => tagDoneLog b n
  | .retire => tagRetireLog b n
  | .data => tagDataLog b n
  | .streams => tagStreamsLog b n

theorem writeTag (e : Loaded l a) (c : Recorded) (h : Active a s (emitAt c.control) n)
    (bank : Prepared a m s c.control) (fit : n < a.b.q.room) :
    ∃ t m', Path engine os.profile a.b (tagLog a.b n c) s t ∧
      Active a t (emitAt c.control + 8) (n+1) ∧ Placed m m' (a.b.atByte n) [tag c.control] ∧
      Prepared a m' t c.control ∧
      Scoped os.profile a.b (tagLog a.b n c) := by
  cases c
  · obtain ⟨t,path,next,wrote,scope⟩ := tagDone e h fit
    obtain ⟨m',put,kept⟩ := Installed.placed bank e.geometry (n := n) (xs := [30]) fit wrote.single
    exact ⟨t,m',path,next,put,kept,scope⟩
  · obtain ⟨t,path,next,wrote,scope⟩ := tagRetire e h fit
    obtain ⟨m',put,kept⟩ := Installed.placed bank e.geometry (n := n) (xs := [25]) fit wrote.single
    exact ⟨t,m',path,next,put,kept,scope⟩
  · obtain ⟨t,path,next,wrote,scope⟩ := tagData e h fit
    obtain ⟨m',put,kept⟩ := Installed.placed bank e.geometry (n := n) (xs := [16]) fit wrote.single
    exact ⟨t,m',path,next,put,kept,scope⟩
  · obtain ⟨t,path,next,wrote,scope⟩ := tagStreams e h fit
    obtain ⟨m',put,kept⟩ := Installed.placed bank e.geometry (n := n) (xs := [18]) fit wrote.single
    exact ⟨t,m',path,next,put,kept,scope⟩

end Quic.AppFrames.X86_64
