import Expected.QuicStreamOutVarint
import Proofs.QuicStreamOutARM64TagSites

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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

def tagResetLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+176,4,[]⟩,
   ⟨b.entry+180,4,[(.write,b.atByte n,1)]⟩]

theorem tagReset (e : Loaded l a) (h : Active a s 176 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine os.profile a.b (tagResetLog a.b n) s t ∧ Active a t 184 (n+1) ∧
      ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 4 ∧
      Scoped os.profile a.b (tagResetLog a.b n) := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.pc = a.b.entry+176 := h.pc
  let u := inst176 s
  have r0 := at_inst176 (s := s) e h.frame h.live p0
  have p1 : u.pc = a.b.entry+180 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have dest : reg u 21 = a.b.atByte n := h.cursor
  let t := inst180 u
  have r1 := at_inst180 (s := u) e h.frame h.live p1 (h.frame.write e _ _ (by rw [dest];exact g.atByteWrite fit))
  have p2 : t.pc = a.b.entry+184 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have store : t.mem = s.mem.write8 (a.b.atByte n) 4 := by rw [← h.cursor];rfl
  have frame : Framed a t := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  have wrote : ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 4 := by
    rw [store];exact byteWrite _ _ _
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.stream,h.connection,?_,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,wrote,?_⟩
  · change Path engine os.profile a.b [⟨a.b.entry+180,4,[(.write,reg u 21,1)]⟩] u t at r1
    rw [dest] at r1
    exact r0.append r1
  · change reg s 21 + 1 = _
    rw [h.cursor,atByte_next]
  refine Scoped.cons (g.observed (d := 176)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 180)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  exact .empty

def tagStopLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+440,4,[]⟩,
   ⟨b.entry+444,4,[(.write,b.atByte n,1)]⟩]

theorem tagStop (e : Loaded l a) (h : Active a s 440 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine os.profile a.b (tagStopLog a.b n) s t ∧ Active a t 448 (n+1) ∧
      ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 5 ∧
      Scoped os.profile a.b (tagStopLog a.b n) := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.pc = a.b.entry+440 := h.pc
  let u := inst440 s
  have r0 := at_inst440 (s := s) e h.frame h.live p0
  have p1 : u.pc = a.b.entry+444 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have dest : reg u 21 = a.b.atByte n := h.cursor
  let t := inst444 u
  have r1 := at_inst444 (s := u) e h.frame h.live p1 (h.frame.write e _ _ (by rw [dest];exact g.atByteWrite fit))
  have p2 : t.pc = a.b.entry+448 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have store : t.mem = s.mem.write8 (a.b.atByte n) 5 := by rw [← h.cursor];rfl
  have frame : Framed a t := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  have wrote : ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 5 := by
    rw [store];exact byteWrite _ _ _
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.stream,h.connection,?_,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,wrote,?_⟩
  · change Path engine os.profile a.b [⟨a.b.entry+444,4,[(.write,reg u 21,1)]⟩] u t at r1
    rw [dest] at r1
    exact r0.append r1
  · change reg s 21 + 1 = _
    rw [h.cursor,atByte_next]
  refine Scoped.cons (g.observed (d := 440)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 444)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  exact .empty

def tagCreditLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+664,4,[]⟩,
   ⟨b.entry+668,4,[(.write,b.atByte n,1)]⟩]

theorem tagCredit (e : Loaded l a) (h : Active a s 664 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine os.profile a.b (tagCreditLog a.b n) s t ∧ Active a t 672 (n+1) ∧
      ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 17 ∧
      Scoped os.profile a.b (tagCreditLog a.b n) := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.pc = a.b.entry+664 := h.pc
  let u := inst664 s
  have r0 := at_inst664 (s := s) e h.frame h.live p0
  have p1 : u.pc = a.b.entry+668 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have dest : reg u 21 = a.b.atByte n := h.cursor
  let t := inst668 u
  have r1 := at_inst668 (s := u) e h.frame h.live p1 (h.frame.write e _ _ (by rw [dest];exact g.atByteWrite fit))
  have p2 : t.pc = a.b.entry+672 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have store : t.mem = s.mem.write8 (a.b.atByte n) 17 := by rw [← h.cursor];rfl
  have frame : Framed a t := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  have wrote : ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 17 := by
    rw [store];exact byteWrite _ _ _
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.stream,h.connection,?_,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,wrote,?_⟩
  · change Path engine os.profile a.b [⟨a.b.entry+668,4,[(.write,reg u 21,1)]⟩] u t at r1
    rw [dest] at r1
    exact r0.append r1
  · change reg s 21 + 1 = _
    rw [h.cursor,atByte_next]
  refine Scoped.cons (g.observed (d := 664)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 668)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  exact .empty

def tagLog (b : Buffers) (n : Nat) : Control → List Event
  | .reset => tagResetLog b n
  | .stop => tagStopLog b n
  | .credit => tagCreditLog b n

theorem writeTag (e : Loaded l a) (c : Control) (h : Active a s (emitAt c) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) (fit : n < a.b.q.room) :
    ∃ t m', Path engine os.profile a.b (tagLog a.b n c) s t ∧
      Active a t (emitAt c + 8) (n+1) ∧ Placed m m' (a.b.atByte n) [tag c] ∧
      Installed os.profile a.b m' (bytes t.mem) (controlSlots a) ∧
      Scoped os.profile a.b (tagLog a.b n c) := by
  cases c
  · obtain ⟨t,path,next,wrote,scope⟩ := tagReset e h fit
    obtain ⟨m',put,kept⟩ := bank.placed e.geometry (n := n) (xs := [4]) fit wrote.single
    exact ⟨t,m',path,next,put,kept,scope⟩
  · obtain ⟨t,path,next,wrote,scope⟩ := tagStop e h fit
    obtain ⟨m',put,kept⟩ := bank.placed e.geometry (n := n) (xs := [5]) fit wrote.single
    exact ⟨t,m',path,next,put,kept,scope⟩
  · obtain ⟨t,path,next,wrote,scope⟩ := tagCredit e h fit
    obtain ⟨m',put,kept⟩ := bank.placed e.geometry (n := n) (xs := [17]) fit wrote.single
    exact ⟨t,m',path,next,put,kept,scope⟩

end Quic.StreamOut.ARM64
