import Proofs.QuicFramesOutApplicationError
import Proofs.QuicFramesOutX86CloseChoice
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

def transportTagLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+350,5,[(.write,b.atByte n,1)]⟩]

theorem transportTagScope (e : Loaded l a) (fit : a.b.start + n < 1184) : Scoped os.profile a.b (transportTagLog a.b n) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 350)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  exact .empty

theorem transportTag (e : Loaded l a) (h : Active a s 350 n)
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine os.profile a.b (transportTagLog a.b n) s t ∧
      Active a t 355 n ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 28 := by
  have g := e.geometry
  let u := inst350 s
  have p0 : s.rip = a.b.entry + 350 := h.pc
  have r0 := at_inst350 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.r12,1)]⟩] s u at r0
  rw [p0,h.cursor] at r0
  have store : u.mem = s.mem.write (a.b.atByte n) 28 := by rw [← h.cursor];rfl
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have fr : Framed a u := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  have wrote : ByteWrite (bytes s.mem) (bytes u.mem) (a.b.atByte n) 28 := by
    rw [store];exact byteWrite _ _ _
  have p1 : u.rip = a.b.entry+355 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨u,r0,⟨fr,p1,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,
    h.live,h.direction,h.ambient⟩,wrote⟩

def applicationTagLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+329,5,[(.write,b.atByte n,1)]⟩,
   ⟨b.entry+334,2,[]⟩]

theorem applicationTagScope (e : Loaded l a) (fit : a.b.start + n < 1184) : Scoped os.profile a.b (applicationTagLog a.b n) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 329)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 334)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem applicationTag (e : Loaded l a) (h : Active a s 329 n)
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine os.profile a.b (applicationTagLog a.b n) s t ∧
      Active a t 355 n ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 29 := by
  have g := e.geometry
  let u := inst329 s
  have p0 : s.rip = a.b.entry + 329 := h.pc
  have r0 := at_inst329 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.r12,1)]⟩] s u at r0
  rw [p0,h.cursor] at r0
  have store : u.mem = s.mem.write (a.b.atByte n) 29 := by rw [← h.cursor];rfl
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have fr : Framed a u := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  have wrote : ByteWrite (bytes s.mem) (bytes u.mem) (a.b.atByte n) 29 := by
    rw [store];exact byteWrite _ _ _
  have p1 : u.rip = a.b.entry+334 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst334 (s := u) e fr h.live p1
  have path : Path engine os.profile a.b (applicationTagLog a.b n) s (inst334 u) := by
    simpa [observe,p1,applicationTagLog] using r0.append r1
  have dest : u.rip+2+19 = a.b.entry+355 := by rw [p1];simp only [BitVec.add_assoc];rfl
  have canon := (e.executable _ (g.site (d := 355) (by rw [size os];decide))).2
  erw [inst334,dest,Cpu.setRipChecked,if_pos canon] at path
  exact ⟨_,path,⟨fr,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,
    h.live,h.direction,h.ambient⟩,wrote⟩

end Quic.FramesOut.X86_64
