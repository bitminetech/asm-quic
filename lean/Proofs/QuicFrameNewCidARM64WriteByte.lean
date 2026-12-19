import Proofs.QuicTlsAppendARM64Loop
import Proofs.QuicFrameNewCidCopy
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Pad

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.ARM64 (compareFlags compareCarry)
theorem byteWrite (m : Memory) (v : Address) (value : BitVec 8) :
    ByteWrite (bytes m) (bytes (m.write8 v value)) v (UInt8.ofBitVec value) := by
  intro q
  have addr (m : Memory) : bytes m q.toNat = UInt8.ofBitVec (m.read8 q) :=
    Quic.StreamAdvance.ARM64.bytes_address m q
  rw [addr,addr]
  by_cases eq : q = v
  · rw [if_pos eq,eq,TlsAppend.ARM64.readWritten]
  · rw [if_neg eq,TlsAppend.ARM64.readUnchanged _ _ _ _ eq]

theorem byteFrame (m : Memory) {v : Address} (ok : a.b.arena.Contains v) (value : BitVec 8) :
    MemoryFrame (Writable os.profile a.b) m (m.write8 v value) :=
  ⟨fun q h => TlsAppend.ARM64.readUnchanged _ _ _ _ (fun eq => h (.inl (eq.symm ▸ ok))),
    fun q => Quic.StreamAdvance.ARM64.perm_write8 _ _ _ _,
    fun q n => TlsAppend.ARM64.readPermPreserved _ _ _ _ _⟩

theorem read_copy {m : Bytes} (e : Loaded load a) {i : Nat} (hi : i < a.input.q.stop)
    (c : Epilogue a m s) (pkt : PacketSame a.b m (original a)) :
    let v := relativeAddress a.b.packet i
    s.mem.read8 v = octet a i := by
  let v := relativeAddress a.b.packet i
  have hit : a.b.source.Contains v := submem (octet_scope e hi)
    (x := v) (by change v.toNat ≤ v.toNat ∧ v.toNat < v.toNat + 1; omega)
  have val := (c.view.packet v hit).trans (congrArg UInt8.toBitVec (pkt v hit))
  change s.mem.read8 v = cpuRead (original a) v
  simpa [cpuRead,bytes,Quic.HeapFree.ARM64.bytes,v.isLt] using val


def storeByte (s : State) (v : Address) (x : UInt8) :=
  {s with mem := s.mem.write8 v x.toBitVec}

theorem Epilogue.byte {m : Bytes} (c : Epilogue a m s) (e : Loaded load a)
    {v : Address} (ok : a.b.arena.Contains v) (x : UInt8) :
    Epilogue a (edit m v x) (storeByte s v x) := by
  have put : ByteWrite (bytes s.mem) (bytes (storeByte s v x).mem) v x := by
    simpa [storeByte] using byteWrite s.mem v x.toBitVec
  have frame : Framed a (storeByte s v x) :=
    c.frame.extend (byteFrame _ ok x.toBitVec)
  refine ⟨frame,put.view c.view,?_,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
  apply c.spill.keep
  intro i hi
  exact put.spill e.geometry ok (save_cell e i hi).read

end Quic.FrameNewCid.ARM64
