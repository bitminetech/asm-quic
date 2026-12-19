import Proofs.QuicTPWriteAppendByte
import Proofs.QuicTPWriteX86Limits

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

theorem storeByte (e : Loaded l a) (f : Framed a s) {v : UInt8} (ok : off < 88)
    (store : t.mem = s.mem.write (dest a.b off) v.toBitVec) :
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
    (src : s.regs.rsi = ptr) (count : s.regs.rcx = BitVec.ofNat 64 ys.length) :
    ∃ t, Runs a (copyLog a.b idx ptr xs.length ys.length) s t ∧
      Scoped os.profile a.b (copyLog a.b idx ptr xs.length ys.length) ∧
      Cursor a m (xs ++ ys) (moveBase idx + 2) t := by
  obtain ⟨t,run,d⟩ := copyBytes e wire fit h.pc h.dst src count h.sp ((congrArg Prod.fst h.carry.ambient).trans e.direction)
  refine ⟨t,run,copyScope e idx wire fit,d.pc,h.data.copy e.geometry d.data,
    h.carry.next d.ambient d.kept,?_,d.sp⟩
  rw [List.length_append]
  exact d.dst

end Quic.TPWrite.X86_64
