import Proofs.QuicFramesOutARM64SuffixTest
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

def firstZeroLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+420,4,[(.write,b.atByte n,1)]⟩,
   ⟨b.entry+424,4,[]⟩]

theorem firstZeroScope (e : Loaded l a) (fit : a.b.start + n < 1184) : Scoped os.profile a.b (firstZeroLog a.b n) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 420)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 424)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstZero (e : Loaded l a) (h : Active a s 420 1)
    (dst : reg s 0 = a.b.atByte n)
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine os.profile a.b (firstZeroLog a.b n) s t ∧
      Active a t 428 (n+1) ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 0 := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.pc = a.b.entry + 420 := h.pc
  let u := inst420 s
  have r0 := at_inst420 e h.frame h.live p0 (h.frame.write e _ _ (by rw [dst];exact g.atByteWrite fit))
  change Path engine os.profile a.b [⟨a.b.entry+420,4,[(.write,reg s 0,1)]⟩] s u at r0
  rw [dst] at r0
  have store : u.mem = s.mem.write8 (a.b.atByte n) 0 := by rw [← dst];rfl
  have fr : Framed a u := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  have wrote : ByteWrite (bytes s.mem) (bytes u.mem) (a.b.atByte n) 0 := by
    rw [store];exact byteWrite _ _ _
  have p1 : u.pc = a.b.entry+424 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let t := inst424 u
  have r1 := at_inst424 (s := u) e fr h.live p1
  have p2 : t.pc = a.b.entry+428 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨t,r0.append r1,⟨fr,p2,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,wrote⟩
  change reg s 0 + 1 = _
  rw [dst,atByte_next]

def extraZeroLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+440,4,[(.write,b.atByte n,1)]⟩]

theorem extraZeroScope (e : Loaded l a) (fit : a.b.start + n < 1184) : Scoped os.profile a.b (extraZeroLog a.b n) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 440)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  exact .empty

theorem extraZero (e : Loaded l a) (h : Active a s 440 n)
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine os.profile a.b (extraZeroLog a.b n) s t ∧
      Active a t 444 (n+1) ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 0 := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.pc = a.b.entry + 440 := h.pc
  let u := inst440 s
  have r0 := at_inst440 e h.frame h.live p0 (h.frame.write e _ _ (by rw [h.cursor];exact g.atByteWrite fit))
  change Path engine os.profile a.b [⟨a.b.entry+440,4,[(.write,reg s 21,1)]⟩] s u at r0
  rw [h.cursor] at r0
  have store : u.mem = s.mem.write8 (a.b.atByte n) 0 := by rw [← h.cursor];rfl
  have fr : Framed a u := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  have wrote : ByteWrite (bytes s.mem) (bytes u.mem) (a.b.atByte n) 0 := by
    rw [store];exact byteWrite _ _ _
  have p1 : u.pc = a.b.entry+444 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  refine ⟨u,r0,⟨fr,p1,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,wrote⟩
  change reg s 21 + 1 = _
  rw [h.cursor,atByte_next]

end Quic.FramesOut.ARM64
