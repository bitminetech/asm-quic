import Proofs.QuicStreamOutX86PutReturn
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutX86GateImage
import Proofs.QuicStreamOutX86LoopSites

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
variable {ring : Load os.profile}

variable {start : Nat} {base : Bytes} {j : Field} {i n : Nat}

open Quic.StreamFrame.Registered (ByteWrite)

theorem iterateField (e : Loaded l a) (m : Moving a base start j s i (n+1)) :
    ∃ t, Path engine os.profile a.b (iterLog os.profile a.b start j i) s t ∧
      Moving a base start j t (i+1) n := by
  have g := e.geometry
  have h : Active a s (loopPC j) start := m.active
  have endAt := m.remaining
  have hit : i < (j.encoded a.b.q).length := by omega
  have dst : s.regs.rdi = fieldDest a.b start i := m.dest
  have wire := g.fieldWrite m.filled.reach hit
  have valid : Writable os.profile a.b (fieldDest a.b start i) :=
    .inr (.inr (.inl (by simpa using offset_in g.wire wire (d := 0) (by decide))))
  have nz : s.regs.rcx ≠ 0 := by rw [m.count];exact fun eq => Nat.succ_ne_zero n ((remainingZero endAt).mp eq)
  let t : Cpu := {s with
    regs := {s.regs with rcx := s.regs.rcx-1, rsi := s.regs.rsi+1, rdi := s.regs.rdi+1}
    mem := s.mem.write s.regs.rdi (s.mem.read s.regs.rsi)}
  have path := runREP e h (t := t) (repeatStep _ h.live h.direction nz)
  have trace : observe s moveByte =
      ⟨a.b.entry + BitVec.ofNat 64 (loopPC j),2,[(.read,fieldSource os.profile a.b j i,1),
        (.write,fieldDest a.b start i,1)]⟩ := by
    simp only [observe,moveByte,if_neg nz,h.pc,m.source,dst]
  rw [trace] at path
  have store : t.mem = s.mem.write (fieldDest a.b start i)
      (s.mem.read (fieldSource os.profile a.b j i)) := by rw [← dst,← m.source]
  have wrote : ByteWrite (bytes s.mem) (bytes t.mem) (fieldDest a.b start i)
      (bytes s.mem (fieldSource os.profile a.b j i).toNat) := by
    rw [store,byteAtAddress]
    exact byteWrite _ _ _
  have filled := m.filled.next g hit wrote
  have after : Framed a t := h.frame.extend (by rw [store];exact byteFrame _ valid _)
  refine ⟨t,path,⟨after,h.pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,filled,?_,by omega,?_,?_⟩
  · change s.regs.rdi+1 = fieldDest a.b start (i+1)
    rw [dst,destNext]
  · change s.regs.rsi+1 = _
    rw [m.source,sourceNext]
  · change s.regs.rcx-1 = _
    rw [m.count,stepRemaining]

end Quic.StreamOut.X86_64
