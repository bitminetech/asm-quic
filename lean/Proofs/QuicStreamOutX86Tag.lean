import Expected.QuicStreamOutVarint
import Proofs.QuicStreamOutX86TagSites

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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

def tagResetLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+198,5,[(.write,b.atByte n,1)]⟩,
   ⟨b.entry+203,3,[]⟩]

theorem tagReset (e : Loaded l a) (h : Active a s 198 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine os.profile a.b (tagResetLog a.b n) s t ∧ Active a t 206 (n+1) ∧
      ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 4 ∧
      Scoped os.profile a.b (tagResetLog a.b n) := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.rip = a.b.entry+198 := h.pc
  let u := inst198 s
  have r0 := at_inst198 (s := s) e h.frame h.live p0
  have p1 : u.rip = a.b.entry+203 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have store : u.mem = s.mem.write (a.b.atByte n) 4 := by rw [← h.cursor];rfl
  have frame : Framed a u := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  let t := inst203 u
  have r1 := at_inst203 (s := u) e frame h.live p1
  have p2 : t.rip = a.b.entry+206 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have wrote : ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 4 := by
    change ByteWrite _ (bytes u.mem) _ _
    rw [store];exact byteWrite _ _ _
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.stream,h.connection,?_,h.limit,h.live,h.direction,h.ambient⟩,wrote,?_⟩
  · simpa [tagResetLog,observe,Ea.addr,Ea.offset,Regs.get,p0,p1,h.cursor] using r0.append r1
  · change s.regs.r12 + 1 = _
    rw [h.cursor,atByte_next]
  refine Scoped.cons (g.observed (d := 198)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 203)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def tagStopLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+484,5,[(.write,b.atByte n,1)]⟩,
   ⟨b.entry+489,3,[]⟩]

theorem tagStop (e : Loaded l a) (h : Active a s 484 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine os.profile a.b (tagStopLog a.b n) s t ∧ Active a t 492 (n+1) ∧
      ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 5 ∧
      Scoped os.profile a.b (tagStopLog a.b n) := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.rip = a.b.entry+484 := h.pc
  let u := inst484 s
  have r0 := at_inst484 (s := s) e h.frame h.live p0
  have p1 : u.rip = a.b.entry+489 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have store : u.mem = s.mem.write (a.b.atByte n) 5 := by rw [← h.cursor];rfl
  have frame : Framed a u := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  let t := inst489 u
  have r1 := at_inst489 (s := u) e frame h.live p1
  have p2 : t.rip = a.b.entry+492 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have wrote : ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 5 := by
    change ByteWrite _ (bytes u.mem) _ _
    rw [store];exact byteWrite _ _ _
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.stream,h.connection,?_,h.limit,h.live,h.direction,h.ambient⟩,wrote,?_⟩
  · simpa [tagStopLog,observe,Ea.addr,Ea.offset,Regs.get,p0,p1,h.cursor] using r0.append r1
  · change s.regs.r12 + 1 = _
    rw [h.cursor,atByte_next]
  refine Scoped.cons (g.observed (d := 484)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 489)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def tagCreditLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+734,5,[(.write,b.atByte n,1)]⟩,
   ⟨b.entry+739,3,[]⟩]

theorem tagCredit (e : Loaded l a) (h : Active a s 734 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine os.profile a.b (tagCreditLog a.b n) s t ∧ Active a t 742 (n+1) ∧
      ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 17 ∧
      Scoped os.profile a.b (tagCreditLog a.b n) := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.rip = a.b.entry+734 := h.pc
  let u := inst734 s
  have r0 := at_inst734 (s := s) e h.frame h.live p0
  have p1 : u.rip = a.b.entry+739 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have store : u.mem = s.mem.write (a.b.atByte n) 17 := by rw [← h.cursor];rfl
  have frame : Framed a u := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  let t := inst739 u
  have r1 := at_inst739 (s := u) e frame h.live p1
  have p2 : t.rip = a.b.entry+742 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have wrote : ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 17 := by
    change ByteWrite _ (bytes u.mem) _ _
    rw [store];exact byteWrite _ _ _
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.stream,h.connection,?_,h.limit,h.live,h.direction,h.ambient⟩,wrote,?_⟩
  · simpa [tagCreditLog,observe,Ea.addr,Ea.offset,Regs.get,p0,p1,h.cursor] using r0.append r1
  · change s.regs.r12 + 1 = _
    rw [h.cursor,atByte_next]
  refine Scoped.cons (g.observed (d := 734)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 739)
    (by rw [size os];decide) (by decide) noAccess) ?_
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

end Quic.StreamOut.X86_64
