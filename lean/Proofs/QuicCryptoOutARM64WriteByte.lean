import Proofs.QuicCryptoOutARM64Recorded
import Proofs.QuicCryptoOutWriteByte
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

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

end Quic.CryptoOut.ARM64
