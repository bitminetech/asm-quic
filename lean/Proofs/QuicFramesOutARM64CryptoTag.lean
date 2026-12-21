import Proofs.QuicFramesOutARM64CryptoTagSites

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

variable {q : Quic.FramesOut.State}

def cryptoTagLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+652,4,[]⟩,
   ⟨b.entry+656,4,[(.write,b.atByte n,1)]⟩]

theorem cryptoTagScope (e : Loaded l a) (fit : a.b.start + n < 1184) : Scoped os.profile a.b (cryptoTagLog a.b n) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 652)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 656)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  exact .empty

private theorem cryptoTagPiece656 (e : Loaded l a) (h : Active a s 656 n)
    (fit : a.b.start+n < 1184) (picked : Chosen a.b s q) (value : reg s 13 = 6) :
    ∃ t, Path engine os.profile a.b
      [⟨a.b.entry+656,4,[(.write,a.b.atByte n,1)]⟩] s t ∧
      Active a t 660 (n+1) ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 6 ∧ Chosen a.b t q := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  let u := s
  have p1 := h.pc
  have dest : reg u 21 = a.b.atByte n := h.cursor
  let t := inst656 u
  have r1 := at_inst656 (s := u) e h.frame h.live p1 (h.frame.write e _ _ (by rw [dest];exact g.atByteWrite fit))
  have p2 : t.pc = a.b.entry+660 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have store : t.mem = s.mem.write8 (a.b.atByte n) 6 := by
    change s.mem.write8 (reg s 21) ((reg s 13).setWidth 8) = _
    rw [value,h.cursor];rfl
  have frame : Framed a t := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.start,h.report,
    h.sprec,h.space,h.live,h.vectors,h.platform⟩,?_,picked⟩
  · change Path engine os.profile a.b [⟨a.b.entry+656,4,[(.write,reg u 21,1)]⟩] u t at r1
    rw [dest] at r1
    exact r1
  · change reg s 21 + 1 = _
    rw [h.cursor,atByte_next]
  · rw [store]; exact byteWrite _ _ _

theorem cryptoTag (e : Loaded l a) (h : Active a s 652 n)
    (fit : a.b.start+n < 1184) (picked : Chosen a.b s q) :
    ∃ t, Path engine os.profile a.b (cryptoTagLog a.b n) s t ∧
      Active a t 660 (n+1) ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 6 ∧ Chosen a.b t q := by
  let u := inst652 s
  have r0 := at_inst652 e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry + 656 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have act : Active a u 656 n :=
    ⟨h.frame,p1,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,
      h.sprec,h.space,h.live,h.vectors,h.platform⟩
  obtain ⟨t,path,go,wrote⟩ := cryptoTagPiece656 e act fit picked rfl
  exact ⟨t,r0.append path,go,wrote⟩

def pingTagLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+1120,4,[]⟩,
   ⟨b.entry+1124,4,[(.write,b.atByte n,1)]⟩]

theorem pingTagScope (e : Loaded l a) (fit : a.b.start + n < 1184) : Scoped os.profile a.b (pingTagLog a.b n) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1120)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1124)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  exact .empty

private theorem pingTagPiece1124 (e : Loaded l a) (h : Active a s 1124 n)
    (fit : a.b.start+n < 1184) (value : reg s 9 = 1) :
    ∃ t, Path engine os.profile a.b
      [⟨a.b.entry+1124,4,[(.write,a.b.atByte n,1)]⟩] s t ∧
      Active a t 1128 (n+1) ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 1 := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  let u := s
  have p1 := h.pc
  have dest : reg u 21 = a.b.atByte n := h.cursor
  let t := inst1124 u
  have r1 := at_inst1124 (s := u) e h.frame h.live p1 (h.frame.write e _ _ (by rw [dest];exact g.atByteWrite fit))
  have p2 : t.pc = a.b.entry+1128 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have store : t.mem = s.mem.write8 (a.b.atByte n) 1 := by
    change s.mem.write8 (reg s 21) ((reg s 9).setWidth 8) = _
    rw [value,h.cursor];rfl
  have frame : Framed a t := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  refine ⟨t,?_,⟨frame,p2,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.start,h.report,
    h.sprec,h.space,h.live,h.vectors,h.platform⟩,?_⟩
  · change Path engine os.profile a.b [⟨a.b.entry+1124,4,[(.write,reg u 21,1)]⟩] u t at r1
    rw [dest] at r1
    exact r1
  · change reg s 21 + 1 = _
    rw [h.cursor,atByte_next]
  · rw [store]; exact byteWrite _ _ _

theorem pingTag (e : Loaded l a) (h : Active a s 1120 n)
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine os.profile a.b (pingTagLog a.b n) s t ∧
      Active a t 1128 (n+1) ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 1 := by
  let u := inst1120 s
  have r0 := at_inst1120 e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry + 1124 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have act : Active a u 1124 n :=
    ⟨h.frame,p1,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,
      h.sprec,h.space,h.live,h.vectors,h.platform⟩
  obtain ⟨t,path,go,wrote⟩ := pingTagPiece1124 e act fit rfl
  exact ⟨t,r0.append path,go,wrote⟩

end Quic.FramesOut.ARM64
