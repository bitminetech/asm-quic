import Proofs.QuicTPWriteAppendByte
import Proofs.QuicTPWriteARM64Limits

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

theorem storeByte (e : Loaded l a) (f : Framed a s) {v : UInt8} (ok : off < 88)
    (store : t.mem = s.mem.write8 (dest a.b off) v.toBitVec) :
    Framed a t ∧ ByteWrite (bytes s.mem) (bytes t.mem) (dest a.b off) v := by
  constructor
  · apply f.extend
    rw [store]
    exact byteFrame _ (e.geometry.packetByte ok) _
  · rw [store]
    exact byteWrite _ _ _

theorem Cursor.copyID {idx : Fin 8} {ptr : Address} {ys : List UInt8}
    (h : Cursor a m xs (moveBase idx) s) (e : Loaded l a)
    (wire : FromBytes os.profile a.b (bytes s.mem) ptr ys)
    (fit : xs.length + ys.length ≤ 88)
    (src : reg s 1 = ptr) (count : reg s 2 = BitVec.ofNat 64 ys.length) :
    ∃ t, Runs a (copyLog a.b idx ptr xs.length ys.length) s t ∧
      Scoped os.profile a.b (copyLog a.b idx ptr xs.length ys.length) ∧
      Cursor a m (xs ++ ys) (moveBase idx + 20) t := by
  obtain ⟨t,run,d⟩ := copyBytes e wire fit h.pc h.dst src count h.sp
  refine ⟨t,run,copyScope e idx wire fit,d.pc,h.data.copy e.geometry d.data,
    h.carry.next d.vector d.kept,?_,d.sp⟩
  rw [List.length_append]
  exact d.dst

end Quic.TPWrite.ARM64
