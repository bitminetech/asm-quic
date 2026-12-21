import Proofs.QuicPacketBuildFour
import Proofs.QuicPacketBuildX86LongSites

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

open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.StreamAdvance.X86_64 (MemoryFrame)

variable {t : Cpu}

theorem storeByte (g : Geometry os.profile a.b) (h : Framed a s) (fit : a.b.start+n < 1184)
    (x : UInt8) (store : t.mem = s.mem.write (a.b.atByte n) x.toBitVec) :
    Framed a t ∧ ByteWrite (bytes s.mem) (bytes t.mem) (a.b.atByte n) x := by
  have live : Writable os.profile a.b (a.b.atByte n) :=
    .inr (.inr (.inl (g.atByteHit fit)))
  refine ⟨h.extend ?_,?_⟩
  · rw [store];exact byteFrame _ live _
  · rw [store];exact byteWrite _ _ _

theorem storeFour (g : Geometry os.profile a.b) (h : Framed a s) (fit : a.b.start+n+4 ≤ 1184)
    (x y z w : UInt8) (store : t.mem =
      (((s.mem.write (a.b.atByte n) x.toBitVec).write (a.b.atByte (n+1)) y.toBitVec).write
        (a.b.atByte (n+2)) z.toBitVec).write (a.b.atByte (n+3)) w.toBitVec) :
    Framed a t ∧ Placed (bytes s.mem) (bytes t.mem) (a.b.atByte n) [x,y,z,w] := by
  have live (i : Nat) (ok : i < 4) : Writable os.profile a.b (a.b.atByte (n+i)) :=
    .inr (.inr (.inl (g.atByteHit (by omega))))
  refine ⟨h.extend ?_,?_⟩
  · rw [store]
    exact MemoryFrame.trans (byteFrame _ (live 0 (by decide)) x.toBitVec)
      (MemoryFrame.trans (byteFrame _ (live 1 (by decide)) y.toBitVec)
        (MemoryFrame.trans (byteFrame _ (live 2 (by decide)) z.toBitVec)
          (byteFrame _ (live 3 (by decide)) w.toBitVec)))
  · rw [store]
    exact placedFour g fit (byteWrite _ _ x.toBitVec) (byteWrite _ _ y.toBitVec)
      (byteWrite _ _ z.toBitVec) (byteWrite _ _ w.toBitVec)

end Quic.PacketBuild.X86_64
