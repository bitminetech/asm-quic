import Proofs.QuicFramesOutX86CryptoTagSites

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

variable {q : Quic.FramesOut.State}

def cryptoTagLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+725,5,[(.write,b.atByte n,1)]⟩,
   ⟨b.entry+730,3,[]⟩]

theorem cryptoTagScope (e : Loaded l a) (fit : a.b.start + n < 1184) : Scoped os.profile a.b (cryptoTagLog a.b n) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 725)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 730)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem cryptoTag (e : Loaded l a) (h : Active a s 725 n)
    (fit : a.b.start+n < 1184) (picked : Chosen a.b s q) :
    ∃ t, Path engine os.profile a.b (cryptoTagLog a.b n) s t ∧
      Active a t 733 (n+1) ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 6 ∧ Chosen a.b t q := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.rip = a.b.entry + 725 := h.pc
  let u := inst725 s
  have r0 := at_inst725 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.r12,1)]⟩] s u at r0
  rw [p0,h.cursor] at r0
  have store : u.mem = s.mem.write (a.b.atByte n) 6 := by rw [← h.cursor];rfl
  have fr : Framed a u := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  have wrote : ByteWrite (bytes s.mem) (bytes u.mem) (a.b.atByte n) 6 := by
    rw [store];exact byteWrite _ _ _
  have p1 : u.rip = a.b.entry+730 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  let t := inst730 u
  have r1 := at_inst730 (s := u) e fr h.live p1
  change Path engine os.profile a.b [⟨u.rip,3,[]⟩] u t at r1
  rw [p1] at r1
  have p2 : t.rip = a.b.entry+733 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨t,r0.append r1,⟨fr,p2,h.sp,h.arena,h.sprec,h.space,h.connection,?_,h.limit,h.live,h.direction,h.ambient⟩,wrote,picked⟩
  change s.regs.r12 + 1 = _
  rw [h.cursor,atByte_next]

def pingTagLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+1209,5,[(.write,b.atByte n,1)]⟩,
   ⟨b.entry+1214,3,[]⟩]

theorem pingTagScope (e : Loaded l a) (fit : a.b.start + n < 1184) : Scoped os.profile a.b (pingTagLog a.b n) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1209)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 1214)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem pingTag (e : Loaded l a) (h : Active a s 1209 n)
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine os.profile a.b (pingTagLog a.b n) s t ∧
      Active a t 1217 (n+1) ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) 1 := by
  have g := e.geometry
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit fit)))
  have p0 : s.rip = a.b.entry + 1209 := h.pc
  let u := inst1209 s
  have r0 := at_inst1209 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.r12,1)]⟩] s u at r0
  rw [p0,h.cursor] at r0
  have store : u.mem = s.mem.write (a.b.atByte n) 1 := by rw [← h.cursor];rfl
  have fr : Framed a u := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  have wrote : ByteWrite (bytes s.mem) (bytes u.mem) (a.b.atByte n) 1 := by
    rw [store];exact byteWrite _ _ _
  have p1 : u.rip = a.b.entry+1214 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  let t := inst1214 u
  have r1 := at_inst1214 (s := u) e fr h.live p1
  change Path engine os.profile a.b [⟨u.rip,3,[]⟩] u t at r1
  rw [p1] at r1
  have p2 : t.rip = a.b.entry+1217 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨t,r0.append r1,⟨fr,p2,h.sp,h.arena,h.sprec,h.space,h.connection,?_,h.limit,h.live,h.direction,h.ambient⟩,wrote⟩
  change s.regs.r12 + 1 = _
  rw [h.cursor,atByte_next]

end Quic.FramesOut.X86_64
