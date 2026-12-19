import Proofs.QuicFrameNewCidCopy
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Pad

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.X86_64 (carry)
theorem byteRead (m : Mem) (v q : Address) (value : Address) :
    (m.writeSize .b v value).read q =
      if q = v then value.setWidth 8 else m.read q := by
  by_cases h : q = v
  · subst q; simp [Mem.writeSize,Mem.writeN,Mem.write,Mem.read]
  · simp [Mem.writeSize,Mem.writeN,Mem.write,Mem.read,h,Ne.symm h]

theorem byteWrite (m : Mem) (v : Address) (value : Address) :
    ByteWrite (bytes m) (bytes (m.writeSize .b v value)) v (UInt8.ofBitVec (value.setWidth 8)) := by
  intro q
  have addr (m : Mem) : bytes m q.toNat = UInt8.ofBitVec (m.read q) :=
    Quic.StreamAdvance.X86_64.bytes_address m q
  rw [addr,addr,byteRead]
  split <;> rfl

theorem byteFrame (m : Mem) {v : Address} (ok : a.b.arena.Contains v) (value : Address) :
    MemoryFrame (Writable os.profile a.b) m (m.writeSize .b v value) := by
  intro q h
  rw [byteRead,if_neg (show q ≠ v from fun eq => h (.inl (eq.symm ▸ ok)))]

theorem read_copy {m : Bytes} (e : Loaded load a) {i : Nat} (hi : i < a.input.q.stop)
    (c : Epilogue a m s) (pkt : PacketSame a.b m (original a)) :
    let v := relativeAddress a.b.packet i
    s.mem.read v = octet a i := by
  let v := relativeAddress a.b.packet i
  have hit : a.b.source.Contains v := submem (octet_scope e hi)
    (x := v) (by change v.toNat ≤ v.toNat ∧ v.toNat < v.toNat + 1; omega)
  have val := (c.view.packet v hit).trans (congrArg UInt8.toBitVec (pkt v hit))
  change s.mem.read v = cpuRead (original a) v
  simpa [cpuRead,bytes,Quic.HeapFree.X86_64.bytes,v.isLt] using val


def storeByte (s : Cpu) (v : Address) (x : UInt8) :=
  {s with mem := s.mem.writeSize .b v (x.toBitVec.setWidth 64)}

theorem Epilogue.byte {m : Bytes} (c : Epilogue a m s) (e : Loaded load a)
    {v : Address} (ok : a.b.arena.Contains v) (x : UInt8) :
    Epilogue a (edit m v x) (storeByte s v x) := by
  have put : ByteWrite (bytes s.mem) (bytes (storeByte s v x).mem) v x := by
    simpa [storeByte] using byteWrite s.mem v (x.toBitVec.setWidth 64)
  have frame : Framed a (storeByte s v x) :=
    c.frame.extend (byteFrame _ ok (x.toBitVec.setWidth 64))
  refine ⟨frame,put.view c.view,?_,c.live,c.ambient,c.r14,c.r15,c.sp⟩
  apply c.spill.keep
  intro i hi
  exact put.spill e.geometry ok (save_cell e i hi).read

end Quic.FrameNewCid.X86_64
