import Proofs.QuicAppFramesRecordArea
import Expected.QuicAppFramesVarint
import Proofs.QuicAppFramesARM64TagSites

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)


open Quic.StreamFrame.Registered (ByteWrite Placed)
variable {n : Nat} {m : Bytes}

def tagDoneLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+140,4,[]⟩,
   ⟨b.entry+144,4,[(.write,b.atByte n,1)]⟩]

theorem tagDone (e : Loaded l a) (h : Active a s 140 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine os.profile a.b (tagDoneLog a.b n) s t ∧ Active a t 148 (n+1) ∧
      ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 30 ∧
      reg t 24 = reg s 24 ∧
      Scoped os.profile a.b (tagDoneLog a.b n) := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.pc = a.b.entry+140 := h.pc
  let u := inst140 s
  have r0 := at_inst140 (s := s) e h.frame h.live p0
  have p1 : u.pc = a.b.entry+144 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have dest : reg u 21 = a.b.atByte n := h.cursor
  let t := inst144 u
  have r1 := at_inst144 (s := u) e h.frame h.live p1 (h.frame.write e _ _ (by rw [dest];exact g.atByteWrite fit))
  have p2 : t.pc = a.b.entry+148 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have store : t.mem = s.mem.write8 (a.b.atByte n) 30 := by rw [← h.cursor];rfl
  have frame : Framed a t := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  have wrote : ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 30 := by
    rw [store];exact byteWrite _ _ _
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,wrote,rfl,?_⟩
  · change Path engine os.profile a.b [⟨a.b.entry+144,4,[(.write,reg u 21,1)]⟩] u t at r1
    rw [dest] at r1
    exact r0.append r1
  · change reg s 21 + 1 = _
    rw [h.cursor,atByte_next]
  refine Scoped.cons (g.observed (d := 140)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 144)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  exact .empty

def tagRetireLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+352,4,[]⟩,
   ⟨b.entry+356,4,[(.write,b.atByte n,1)]⟩]

theorem tagRetire (e : Loaded l a) (h : Active a s 352 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine os.profile a.b (tagRetireLog a.b n) s t ∧ Active a t 360 (n+1) ∧
      ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 25 ∧
      reg t 24 = reg s 24 ∧
      Scoped os.profile a.b (tagRetireLog a.b n) := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.pc = a.b.entry+352 := h.pc
  let u := inst352 s
  have r0 := at_inst352 (s := s) e h.frame h.live p0
  have p1 : u.pc = a.b.entry+356 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have dest : reg u 21 = a.b.atByte n := h.cursor
  let t := inst356 u
  have r1 := at_inst356 (s := u) e h.frame h.live p1 (h.frame.write e _ _ (by rw [dest];exact g.atByteWrite fit))
  have p2 : t.pc = a.b.entry+360 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have store : t.mem = s.mem.write8 (a.b.atByte n) 25 := by rw [← h.cursor];rfl
  have frame : Framed a t := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  have wrote : ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 25 := by
    rw [store];exact byteWrite _ _ _
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,wrote,rfl,?_⟩
  · change Path engine os.profile a.b [⟨a.b.entry+356,4,[(.write,reg u 21,1)]⟩] u t at r1
    rw [dest] at r1
    exact r0.append r1
  · change reg s 21 + 1 = _
    rw [h.cursor,atByte_next]
  refine Scoped.cons (g.observed (d := 352)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 356)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  exact .empty

def tagDataLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+508,4,[]⟩,
   ⟨b.entry+512,4,[(.write,b.atByte n,1)]⟩]

theorem tagData (e : Loaded l a) (h : Active a s 508 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine os.profile a.b (tagDataLog a.b n) s t ∧ Active a t 516 (n+1) ∧
      ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 16 ∧
      reg t 24 = reg s 24 ∧
      Scoped os.profile a.b (tagDataLog a.b n) := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.pc = a.b.entry+508 := h.pc
  let u := inst508 s
  have r0 := at_inst508 (s := s) e h.frame h.live p0
  have p1 : u.pc = a.b.entry+512 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have dest : reg u 21 = a.b.atByte n := h.cursor
  let t := inst512 u
  have r1 := at_inst512 (s := u) e h.frame h.live p1 (h.frame.write e _ _ (by rw [dest];exact g.atByteWrite fit))
  have p2 : t.pc = a.b.entry+516 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have store : t.mem = s.mem.write8 (a.b.atByte n) 16 := by rw [← h.cursor];rfl
  have frame : Framed a t := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  have wrote : ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 16 := by
    rw [store];exact byteWrite _ _ _
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,wrote,rfl,?_⟩
  · change Path engine os.profile a.b [⟨a.b.entry+512,4,[(.write,reg u 21,1)]⟩] u t at r1
    rw [dest] at r1
    exact r0.append r1
  · change reg s 21 + 1 = _
    rw [h.cursor,atByte_next]
  refine Scoped.cons (g.observed (d := 508)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 512)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  exact .empty

def tagStreamsLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+668,4,[]⟩,
   ⟨b.entry+672,4,[(.write,b.atByte n,1)]⟩]

theorem tagStreams (e : Loaded l a) (h : Active a s 668 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine os.profile a.b (tagStreamsLog a.b n) s t ∧ Active a t 676 (n+1) ∧
      ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 18 ∧
      reg t 24 = reg s 24 ∧
      Scoped os.profile a.b (tagStreamsLog a.b n) := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.pc = a.b.entry+668 := h.pc
  let u := inst668 s
  have r0 := at_inst668 (s := s) e h.frame h.live p0
  have p1 : u.pc = a.b.entry+672 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have dest : reg u 21 = a.b.atByte n := h.cursor
  let t := inst672 u
  have r1 := at_inst672 (s := u) e h.frame h.live p1 (h.frame.write e _ _ (by rw [dest];exact g.atByteWrite fit))
  have p2 : t.pc = a.b.entry+676 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have store : t.mem = s.mem.write8 (a.b.atByte n) 18 := by rw [← h.cursor];rfl
  have frame : Framed a t := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  have wrote : ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 18 := by
    rw [store];exact byteWrite _ _ _
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,wrote,rfl,?_⟩
  · change Path engine os.profile a.b [⟨a.b.entry+672,4,[(.write,reg u 21,1)]⟩] u t at r1
    rw [dest] at r1
    exact r0.append r1
  · change reg s 21 + 1 = _
    rw [h.cursor,atByte_next]
  refine Scoped.cons (g.observed (d := 668)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 672)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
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
  · obtain ⟨t,path,next,wrote,keep,scope⟩ := tagDone e h fit
    obtain ⟨m',put,kept⟩ := bank.1.placed e.geometry (n := n) (xs := [30]) fit wrote.single
    exact ⟨t,m',path,next,put,⟨kept,fun eq => keep.trans (bank.2 eq)⟩,scope⟩
  · obtain ⟨t,path,next,wrote,keep,scope⟩ := tagRetire e h fit
    obtain ⟨m',put,kept⟩ := bank.1.placed e.geometry (n := n) (xs := [25]) fit wrote.single
    exact ⟨t,m',path,next,put,⟨kept,fun eq => keep.trans (bank.2 eq)⟩,scope⟩
  · obtain ⟨t,path,next,wrote,keep,scope⟩ := tagData e h fit
    obtain ⟨m',put,kept⟩ := bank.1.placed e.geometry (n := n) (xs := [16]) fit wrote.single
    exact ⟨t,m',path,next,put,⟨kept,fun eq => keep.trans (bank.2 eq)⟩,scope⟩
  · obtain ⟨t,path,next,wrote,keep,scope⟩ := tagStreams e h fit
    obtain ⟨m',put,kept⟩ := bank.1.placed e.geometry (n := n) (xs := [18]) fit wrote.single
    exact ⟨t,m',path,next,put,⟨kept,fun eq => keep.trans (bank.2 eq)⟩,scope⟩

end Quic.AppFrames.ARM64
