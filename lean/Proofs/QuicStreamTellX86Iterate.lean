import Proofs.QuicStreamTellX86Moving

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Move} {len i n : Nat}

theorem iterateByte (e : Loaded l a) (z : Shift a.b q len)
    (loop : Moving a m slots q len s i (n+1)) :
    ∃ t, Path engine os.profile a.b (iterLog a.b q i) s t ∧
      Moving a m slots q len t (i+1) n := by
  have g := e.geometry
  have h : Active a s 515 := loop.active
  have endAt := loop.remaining
  have hit : i < len := by omega
  have dst := loop.dest
  have wire := z.write g hit
  have valid : Writable os.profile a.b (atByte q.dst i) :=
    .inl (offset_in g.state z.dst hit)
  have nz : s.regs.rcx ≠ 0 := by rw [loop.count];exact fun eq => Nat.succ_ne_zero n ((z.zero endAt).mp eq)
  let t : Cpu := {s with
    regs := {s.regs with rcx := s.regs.rcx-1, rsi := s.regs.rsi+1, rdi := s.regs.rdi+1}
    mem := s.mem.write s.regs.rdi (s.mem.read s.regs.rsi)}
  have path := runREP e h (t := t) (repeatStep _ h.live h.direction nz)
  have trace : observe s moveByte =
      ⟨a.b.entry + 515,2,[(.read,atByte q.src i,1),
        (.write,atByte q.dst i,1)]⟩ := by
    simp only [observe,moveByte,if_neg nz,h.pc,loop.source,dst];rfl
  rw [trace] at path
  have store : t.mem = s.mem.write (atByte q.dst i)
      (s.mem.read (atByte q.src i)) := by rw [← dst,← loop.source]
  have wrote : ByteWrite (bytes s.mem) (bytes t.mem) (atByte q.dst i)
      (bytes s.mem (atByte q.src i).toNat) := by
    rw [store,show bytes s.mem (atByte q.src i).toNat = UInt8.ofBitVec (s.mem.read (atByte q.src i)) from Quic.StreamAdvance.X86_64.bytes_address _ _]
    exact byteWrite _ _ _
  have filled := z.step g hit loop.bank wrote
  have after : Framed a t := h.frame.extend (by rw [store];exact byteFrame _ valid _)
  refine ⟨t,path,⟨⟨after,h.pc,h.sp,h.arena,h.actions,h.stream,h.connection,h.live,h.direction,h.ambient⟩,
    filled,by omega,?_,?_,?_⟩⟩
  · change s.regs.rsi+1 = _
    rw [loop.source,atByte_succ]
  · change s.regs.rdi+1 = _
    rw [dst,atByte_succ]
  · change s.regs.rcx-1 = _
    rw [loop.count,decrease]

end Quic.StreamTell.X86_64
