import Proofs.QuicFramesOutApplicationError
import Proofs.QuicFramesOutARM64Select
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

def fallbackLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+304,4,[]⟩,
   ⟨b.entry+308,4,[(.write,b.atByte n,1)]⟩,
   ⟨b.entry+312,4,[]⟩,
   ⟨b.entry+316,4,[(.write,b.atByte (n+1),1)]⟩,
   ⟨b.entry+320,4,[(.write,b.atByte (n+2),1)]⟩,
   ⟨b.entry+324,4,[(.write,b.atByte (n+3),1)]⟩,
   ⟨b.entry+328,4,[]⟩]

theorem fallbackScope (e : Loaded l a) (fit : a.b.start+n+4 ≤ 1184) :
    Scoped os.profile a.b (fallbackLog a.b n) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 304)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 308)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite (n := n) (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 312)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 316)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte (n+1),1)) (g.atByteWrite (n := n+1) (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 320)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte (n+2),1)) (g.atByteWrite (n := n+2) (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 324)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte (n+3),1)) (g.atByteWrite (n := n+3) (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 328)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem piece304 (e : Loaded l a) (h : Active a s 304 n)
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine os.profile a.b
      [⟨a.b.entry+304,4,[]⟩,⟨a.b.entry+308,4,[(.write,a.b.atByte n,1)]⟩] s t ∧
      Active a t 312 (n+1) ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 28 := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  let u := inst304 s
  have r0 := at_inst304 e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry+308 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have dest : reg u 21 = a.b.atByte n := h.cursor
  let t := inst308 u
  have r1 := at_inst308 (s := u) e h.frame h.live p1 (h.frame.write e _ _ (by rw [dest];exact g.atByteWrite fit))
  have p2 : t.pc = a.b.entry+312 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have store : t.mem = s.mem.write8 (a.b.atByte n) 28 := by
    rw [← h.cursor];rfl
  have frame : Framed a t := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.start,h.report,
    h.sprec,h.space,h.live,h.vectors,h.platform⟩,?_⟩
  · change Path engine os.profile a.b [⟨a.b.entry+308,4,[(.write,reg u 21,1)]⟩] u t at r1
    rw [dest] at r1
    exact r0.append r1
  · change reg s 21 + 1 = _
    rw [h.cursor,atByte_next]
  · rw [store]; exact byteWrite _ _ _

private theorem piece312 (e : Loaded l a) (h : Active a s 312 n)
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine os.profile a.b
      [⟨a.b.entry+312,4,[]⟩,⟨a.b.entry+316,4,[(.write,a.b.atByte n,1)]⟩] s t ∧
      Active a t 320 (n+1) ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 12 := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  let u := inst312 s
  have r0 := at_inst312 e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry+316 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have dest : reg u 21 = a.b.atByte n := h.cursor
  let t := inst316 u
  have r1 := at_inst316 (s := u) e h.frame h.live p1 (h.frame.write e _ _ (by rw [dest];exact g.atByteWrite fit))
  have p2 : t.pc = a.b.entry+320 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have store : t.mem = s.mem.write8 (a.b.atByte n) 12 := by
    rw [← h.cursor];rfl
  have frame : Framed a t := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.start,h.report,
    h.sprec,h.space,h.live,h.vectors,h.platform⟩,?_⟩
  · change Path engine os.profile a.b [⟨a.b.entry+316,4,[(.write,reg u 21,1)]⟩] u t at r1
    rw [dest] at r1
    exact r0.append r1
  · change reg s 21 + 1 = _
    rw [h.cursor,atByte_next]
  · rw [store]; exact byteWrite _ _ _

private theorem piece320 (e : Loaded l a) (h : Active a s 320 n)
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine os.profile a.b
      [⟨a.b.entry+320,4,[(.write,a.b.atByte n,1)]⟩] s t ∧
      Active a t 324 (n+1) ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 0 := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  let u := s
  have p1 := h.pc
  have dest : reg u 21 = a.b.atByte n := h.cursor
  let t := inst320 u
  have r1 := at_inst320 (s := u) e h.frame h.live p1 (h.frame.write e _ _ (by rw [dest];exact g.atByteWrite fit))
  have p2 : t.pc = a.b.entry+324 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have store : t.mem = s.mem.write8 (a.b.atByte n) 0 := by
    rw [← h.cursor];rfl
  have frame : Framed a t := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.start,h.report,
    h.sprec,h.space,h.live,h.vectors,h.platform⟩,?_⟩
  · change Path engine os.profile a.b [⟨a.b.entry+320,4,[(.write,reg u 21,1)]⟩] u t at r1
    rw [dest] at r1
    exact r1
  · change reg s 21 + 1 = _
    rw [h.cursor,atByte_next]
  · rw [store]; exact byteWrite _ _ _

private theorem piece324 (e : Loaded l a) (h : Active a s 324 n)
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine os.profile a.b
      [⟨a.b.entry+324,4,[(.write,a.b.atByte n,1)]⟩] s t ∧
      Active a t 328 (n+1) ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 0 := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  let u := s
  have p1 := h.pc
  have dest : reg u 21 = a.b.atByte n := h.cursor
  let t := inst324 u
  have r1 := at_inst324 (s := u) e h.frame h.live p1 (h.frame.write e _ _ (by rw [dest];exact g.atByteWrite fit))
  have p2 : t.pc = a.b.entry+328 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have store : t.mem = s.mem.write8 (a.b.atByte n) 0 := by
    rw [← h.cursor];rfl
  have frame : Framed a t := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.start,h.report,
    h.sprec,h.space,h.live,h.vectors,h.platform⟩,?_⟩
  · change Path engine os.profile a.b [⟨a.b.entry+324,4,[(.write,reg u 21,1)]⟩] u t at r1
    rw [dest] at r1
    exact r1
  · change reg s 21 + 1 = _
    rw [h.cursor,atByte_next]
  · rw [store]; exact byteWrite _ _ _

theorem emitFallback (e : Loaded l a) (h : Active a s 304 n)
    (fit : a.b.start+n+4 ≤ 1184) :
    ∃ t, Path engine os.profile a.b (fallbackLog a.b n) s t ∧
      Active a t 444 (n+4) ∧ Placed (bytes s.mem) (bytes t.mem) (a.b.atByte n) fallback := by
  have g := e.geometry
  obtain ⟨u1,r0,h1,b0⟩ := piece304 e h (by omega)
  obtain ⟨u2,r1,h2,b1⟩ := piece312 e h1 (by omega)
  obtain ⟨u3,r2,h3,b2⟩ := piece320 e h2 (by omega)
  obtain ⟨u4,r3,h4,b3⟩ := piece324 e h3 (by omega)
  let t := inst328 u4
  have r4 := at_inst328 e h4.frame h4.live h4.pc
  have dest : t.pc = a.b.entry+444 := by
    change u4.pc + 116 = _
    rw [h4.pc,BitVec.add_assoc];rfl
  exact ⟨t,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨h4.frame,dest,h4.sp,h4.arena,h4.packet,h4.connection,h4.cursor,h4.limit,h4.start,
      h4.report,h4.sprec,h4.space,h4.live,h4.vectors,h4.platform⟩,placedFallback g fit b0 b1 b2 b3⟩

end Quic.FramesOut.ARM64
