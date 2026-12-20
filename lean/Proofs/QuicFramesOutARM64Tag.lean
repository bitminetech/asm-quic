import Proofs.QuicFramesOutApplicationError
import Proofs.QuicFramesOutARM64CloseChoice
import Proofs.QuicFramesOutWord

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite Placed)

def transportTagLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+332,4,[]⟩,
   ⟨b.entry+336,4,[(.write,b.atByte n,1)]⟩]

theorem transportTagScope (e : Loaded l a) (fit : a.b.start + n < 1184) : Scoped os.profile a.b (transportTagLog a.b n) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 332)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 336)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  exact .empty

private theorem transportTagPiece336 (e : Loaded l a) (h : Active a s 336 n)
    (fit : a.b.start+n < 1184) (value : reg s 9 = 28) :
    ∃ t, Path engine os.profile a.b
      [⟨a.b.entry+336,4,[(.write,a.b.atByte n,1)]⟩] s t ∧
      Active a t 340 (n+1) ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 28 := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  let u := s
  have p1 := h.pc
  have dest : reg u 21 = a.b.atByte n := h.cursor
  let t := inst336 u
  have r1 := at_inst336 (s := u) e h.frame h.live p1 (h.frame.write e _ _ (by rw [dest];exact g.atByteWrite fit))
  have p2 : t.pc = a.b.entry+340 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have store : t.mem = s.mem.write8 (a.b.atByte n) 28 := by
    change s.mem.write8 (reg s 21) ((reg s 9).setWidth 8) = _
    rw [value,h.cursor];rfl
  have frame : Framed a t := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.start,h.report,
    h.sprec,h.space,h.live,h.vectors,h.platform⟩,?_⟩
  · change Path engine os.profile a.b [⟨a.b.entry+336,4,[(.write,reg u 21,1)]⟩] u t at r1
    rw [dest] at r1
    exact r1
  · change reg s 21 + 1 = _
    rw [h.cursor,atByte_next]
  · rw [store]; exact byteWrite _ _ _

theorem transportTag (e : Loaded l a) (h : Active a s 332 n)
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine os.profile a.b (transportTagLog a.b n) s t ∧
      Active a t 340 (n+1) ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 28 := by
  let u := inst332 s
  have r0 := at_inst332 e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry + 336 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have act : Active a u 336 n :=
    ⟨h.frame,p1,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,
      h.sprec,h.space,h.live,h.vectors,h.platform⟩
  obtain ⟨t,path,go,wrote⟩ := transportTagPiece336 e act fit rfl
  exact ⟨t,r0.append path,go,wrote⟩

def applicationTagLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+296,4,[]⟩,
   ⟨b.entry+300,4,[]⟩,
   ⟨b.entry+336,4,[(.write,b.atByte n,1)]⟩]

theorem applicationTagScope (e : Loaded l a) (fit : a.b.start + n < 1184) : Scoped os.profile a.b (applicationTagLog a.b n) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 296)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 300)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 336)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  exact .empty

private theorem applicationTagPiece336 (e : Loaded l a) (h : Active a s 336 n)
    (fit : a.b.start+n < 1184) (value : reg s 9 = 29) :
    ∃ t, Path engine os.profile a.b
      [⟨a.b.entry+336,4,[(.write,a.b.atByte n,1)]⟩] s t ∧
      Active a t 340 (n+1) ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 29 := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  let u := s
  have p1 := h.pc
  have dest : reg u 21 = a.b.atByte n := h.cursor
  let t := inst336 u
  have r1 := at_inst336 (s := u) e h.frame h.live p1 (h.frame.write e _ _ (by rw [dest];exact g.atByteWrite fit))
  have p2 : t.pc = a.b.entry+340 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have store : t.mem = s.mem.write8 (a.b.atByte n) 29 := by
    change s.mem.write8 (reg s 21) ((reg s 9).setWidth 8) = _
    rw [value,h.cursor];rfl
  have frame : Framed a t := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.start,h.report,
    h.sprec,h.space,h.live,h.vectors,h.platform⟩,?_⟩
  · change Path engine os.profile a.b [⟨a.b.entry+336,4,[(.write,reg u 21,1)]⟩] u t at r1
    rw [dest] at r1
    exact r1
  · change reg s 21 + 1 = _
    rw [h.cursor,atByte_next]
  · rw [store]; exact byteWrite _ _ _

theorem applicationTag (e : Loaded l a) (h : Active a s 296 n)
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine os.profile a.b (applicationTagLog a.b n) s t ∧
      Active a t 340 (n+1) ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 29 := by
  let u := inst296 s
  have r0 := at_inst296 e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry + 300 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  let v := inst300 u
  have r1 := at_inst300 (s := u) e h.frame h.live p1
  have p2 : v.pc = a.b.entry + 336 := by
    change u.pc+36 = _
    rw [p1,BitVec.add_assoc];rfl
  have act : Active a v 336 n :=
    ⟨h.frame,p2,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,
      h.sprec,h.space,h.live,h.vectors,h.platform⟩
  obtain ⟨t,path,go,wrote⟩ := applicationTagPiece336 e act fit rfl
  exact ⟨t,r0.append (r1.append path),go,wrote⟩

end Quic.FramesOut.ARM64
