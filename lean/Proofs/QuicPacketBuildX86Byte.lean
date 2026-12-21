import Proofs.QuicPacketBuildWire
import X86.Theorems
import Proofs.QuicPacketBuildX86Form

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.StreamFrame.Registered (ByteWrite)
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

open Quic.StreamAdvance.X86_64 (MemoryFrame)

theorem byteRead (m : Mem) (v q : Address) (value : BitVec 8) :
    (m.write v value).read q =
      if q = v then value else m.read q := by
  by_cases h : q = v
  · subst q; simp [Mem.write,Mem.read]
  · simp [Mem.write,Mem.read,h,Ne.symm h]

theorem byteAtAddress (m : Mem) (x : Address) :
    bytes m x.toNat = UInt8.ofBitVec (m.read x) :=
  Quic.StreamAdvance.X86_64.bytes_address m x

theorem byteWrite (m : Mem) (v : Address) (value : BitVec 8) :
    ByteWrite (bytes m) (bytes (m.write v value)) v (UInt8.ofBitVec (value)) := by
  intro q
  have addr (m : Mem) : bytes m q.toNat = UInt8.ofBitVec (m.read q) :=
    Quic.StreamAdvance.X86_64.bytes_address m q
  rw [addr,addr,byteRead]
  split <;> rfl

theorem byteFrame (m : Mem) {v : Address} (ok : Writable os.profile a.b v) (value : BitVec 8) :
    MemoryFrame (Writable os.profile a.b) m (m.write v value) := by
  intro q h
  rw [byteRead,if_neg (show q ≠ v from fun eq => h (eq.symm ▸ ok))]

end Quic.PacketBuild.X86_64
