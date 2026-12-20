import Proofs.QuicFramesOutApplicationError
import Proofs.QuicFramesOutX86Select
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

def fallbackLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+336,8,[(.write,b.atByte n,4)]⟩,
   ⟨b.entry+344,4,[]⟩,
   ⟨b.entry+348,2,[]⟩]

theorem fallbackScope (e : Loaded l a) (fit : a.b.start+n+4 ≤ 1184) :
    Scoped os.profile a.b (fallbackLog a.b n) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 336)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,4)) (g.wireFour fit))) ?_
  refine Scoped.cons (g.observed (d := 344)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 348)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem emitFallback (e : Loaded l a) (h : Active a s 336 n)
    (fit : a.b.start+n+4 ≤ 1184) :
    ∃ t, Path engine os.profile a.b (fallbackLog a.b n) s t ∧
      Active a t 457 (n+4) ∧ Placed (bytes s.mem) (bytes t.mem) (a.b.atByte n) fallback := by
  have g := e.geometry
  let u := inst336 s
  have p0 : s.rip = a.b.entry + 336 := h.pc
  have r0 := at_inst336 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,8,[(.write,s.regs.r12,4)]⟩] s u at r0
  rw [p0,h.cursor] at r0
  let m1 := s.mem.write (a.b.atByte n) 28
  let m2 := m1.write (a.b.atByte (n+1)) 12
  let m3 := m2.write (a.b.atByte (n+2)) 0
  let m4 := m3.write (a.b.atByte (n+3)) 0
  have store : u.mem = m4 := by
    change s.mem.writeSize .d s.regs.r12 3100 = _
    rw [h.cursor]
    unfold m4 m3 m2 m1
    rw [← atByte_next a.b (n+2),← atByte_next a.b (n+1),← atByte_next a.b n]
    rfl
  have live (i : Nat) (ok : i < 4) : Writable os.profile a.b (a.b.atByte (n+i)) :=
    .inr (.inr (.inl (g.atByteHit (by omega))))
  have fr : Framed a u := by
    apply h.frame.extend
    rw [store]
    exact Quic.StreamAdvance.X86_64.MemoryFrame.trans (byteFrame _ (live 0 (by decide)) 28)
      (Quic.StreamAdvance.X86_64.MemoryFrame.trans (byteFrame _ (live 1 (by decide)) 12)
        (Quic.StreamAdvance.X86_64.MemoryFrame.trans (byteFrame _ (live 2 (by decide)) 0)
          (byteFrame _ (live 3 (by decide)) 0)))
  have wrote : Placed (bytes s.mem) (bytes u.mem) (a.b.atByte n) fallback := by
    rw [store]
    exact placedFallback g fit (byteWrite _ _ 28) (byteWrite _ _ 12)
      (byteWrite _ _ 0) (byteWrite _ _ 0)
  have p1 : u.rip = a.b.entry+344 := by
    change s.rip+8 = _
    rw [p0,BitVec.add_assoc];rfl
  let v := inst344 u
  have r1 := at_inst344 (s := u) e fr h.live p1
  have p2 : v.rip = a.b.entry+348 := by
    change u.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst348 (s := v) e fr h.live p2
  have path : Path engine os.profile a.b (fallbackLog a.b n) s (inst348 v) := by
    simpa [observe,p1,p2,fallbackLog] using r0.append (r1.append r2)
  have dest : v.rip+2+107 = a.b.entry+457 := by rw [p2];simp only [BitVec.add_assoc];rfl
  have canon := (e.executable _ (g.site (d := 457) (by rw [size os];decide))).2
  erw [inst348,dest,Cpu.setRipChecked,if_pos canon] at path
  refine ⟨_,path,⟨fr,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,?_,h.limit,
    h.live,h.direction,h.ambient⟩,wrote⟩
  change s.regs.r12 + 4 = _
  rw [h.cursor]
  exact atByte_add _ _ _

end Quic.FramesOut.X86_64
