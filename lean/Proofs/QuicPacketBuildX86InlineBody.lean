import Proofs.QuicPacketBuildX86Inline

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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

variable {q : Transfer} {j : MoveSite}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.StreamRead (address)
variable {i : Nat} {base : Bytes}

theorem inlineByte (e : Loaded l a) (m : Inline a q base s j.off i (n+1)) :
    ∃ t, Path engine os.profile a.b (inlineStepLog j a.b q i) s t ∧
      Inline a q base t j.off (i+1) n := by
  have g := e.geometry
  have h : Active a s j.off a.b.cursor := m.active
  have endAt := m.remaining
  have hit : i < q.count := by omega
  have dst : s.regs.rdi = address (q.dst a.b) i := m.dst
  have valid : Writable os.profile a.b (address (q.dst a.b) i) :=
    .inr (.inr (.inl (m.filled.room.dstHit g hit)))
  have nz : s.regs.rcx ≠ 0 := by rw [m.count];exact m.nonzero
  let t : Cpu := {s with
    regs := {s.regs with rcx := s.regs.rcx-1, rsi := s.regs.rsi+1, rdi := s.regs.rdi+1}
    mem := s.mem.write s.regs.rdi (s.mem.read s.regs.rsi)}
  have path := inlineREP e j h (t := t) (repeatStep _ h.live h.direction nz)
  have trace : observe s moveByte =
      ⟨a.b.entry + j.off,2,[(.read,address (q.src) i,1),
        (.write,address (q.dst a.b) i,1)]⟩ := by
    simp only [observe,moveByte,if_neg nz,h.pc,m.src,dst]
    rfl
  rw [trace] at path
  have store : t.mem = s.mem.write (address (q.dst a.b) i)
      (s.mem.read (address (q.src) i)) := by rw [← dst,← m.src]
  have wrote : ByteWrite (bytes s.mem) (bytes t.mem) (address (q.dst a.b) i)
      (bytes s.mem (address (q.src) i).toNat) := by
    rw [store,byteAtAddress]
    exact byteWrite _ _ _
  have filled := m.filled.byte g hit wrote
  have after : Framed a t := h.frame.extend (by rw [store];exact byteFrame _ valid _)
  refine ⟨t,path,⟨after,h.pc,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,filled,by omega,?_,?_,?_⟩
  · change s.regs.rdi+1 = address (q.dst a.b) (i+1)
    rw [dst,address,address,BitVec.ofNat_add,BitVec.add_assoc];rfl
  · change s.regs.rsi+1 = _
    rw [m.src,address,address,BitVec.ofNat_add,BitVec.add_assoc];rfl
  · change s.regs.rcx-1 = _
    rw [m.count,stepRemaining]

end Quic.PacketBuild.X86_64
