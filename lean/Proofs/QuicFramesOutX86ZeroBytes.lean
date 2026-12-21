import Proofs.QuicFramesOutX86SuffixTest
import Proofs.QuicFramesOutWord

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite Placed)

def firstZeroLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+432,3,[(.write,b.atByte n,1)]⟩,
   ⟨b.entry+435,4,[]⟩]

theorem firstZeroScope (e : Loaded l a) (fit : a.b.start + n < 1184) : Scoped os.profile a.b (firstZeroLog a.b n) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 432)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 435)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstZero (e : Loaded l a) (h : Active a s 432 0)
    (dst : s.regs.rax = a.b.atByte n)
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine os.profile a.b (firstZeroLog a.b n) s t ∧
      Active a t 439 (n+1) ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 0 := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.rip = a.b.entry + 432 := h.pc
  let u := inst432 s
  have r0 := at_inst432 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,3,[(.write,s.regs.rax,1)]⟩] s u at r0
  rw [p0,dst] at r0
  have store : u.mem = s.mem.write (a.b.atByte n) 0 := by rw [← dst];rfl
  have fr : Framed a u := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  have wrote : ByteWrite (bytes s.mem) (bytes u.mem) (a.b.atByte n) 0 := by
    rw [store];exact byteWrite _ _ _
  have p1 : u.rip = a.b.entry+435 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  let t := inst435 u
  have r1 := at_inst435 (s := u) e fr h.live p1
  change Path engine os.profile a.b [⟨u.rip,4,[]⟩] u t at r1
  rw [p1] at r1
  have p2 : t.rip = a.b.entry+439 := by
    change u.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨t,r0.append r1,⟨fr,p2,h.sp,h.arena,h.sprec,h.space,h.connection,?_,h.limit,h.live,h.direction,h.ambient⟩,wrote⟩
  change s.regs.rax + 1 = _
  rw [dst,atByte_next]

def extraZeroLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+449,5,[(.write,b.atByte n,1)]⟩,
   ⟨b.entry+454,3,[]⟩]

theorem extraZeroScope (e : Loaded l a) (fit : a.b.start + n < 1184) : Scoped os.profile a.b (extraZeroLog a.b n) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 449)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 454)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem extraZero (e : Loaded l a) (h : Active a s 449 n)
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine os.profile a.b (extraZeroLog a.b n) s t ∧
      Active a t 457 (n+1) ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 0 := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.rip = a.b.entry + 449 := h.pc
  let u := inst449 s
  have r0 := at_inst449 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.r12,1)]⟩] s u at r0
  rw [p0,h.cursor] at r0
  have store : u.mem = s.mem.write (a.b.atByte n) 0 := by rw [← h.cursor];rfl
  have fr : Framed a u := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  have wrote : ByteWrite (bytes s.mem) (bytes u.mem) (a.b.atByte n) 0 := by
    rw [store];exact byteWrite _ _ _
  have p1 : u.rip = a.b.entry+454 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  let t := inst454 u
  have r1 := at_inst454 (s := u) e fr h.live p1
  change Path engine os.profile a.b [⟨u.rip,3,[]⟩] u t at r1
  rw [p1] at r1
  have p2 : t.rip = a.b.entry+457 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨t,r0.append r1,⟨fr,p2,h.sp,h.arena,h.sprec,h.space,h.connection,?_,h.limit,h.live,h.direction,h.ambient⟩,wrote⟩
  change s.regs.r12 + 1 = _
  rw [h.cursor,atByte_next]

end Quic.FramesOut.X86_64
