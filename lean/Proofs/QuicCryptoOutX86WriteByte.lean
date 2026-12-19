import Proofs.QuicCryptoOutX86Recorded
import Proofs.QuicCryptoOutWriteByte
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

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

end Quic.CryptoOut.X86_64
