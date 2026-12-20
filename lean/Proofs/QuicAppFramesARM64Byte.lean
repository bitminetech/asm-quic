import Proofs.QuicAppFramesWire
import Proofs.QuicTlsAppendARM64Loop
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64Admission

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.StreamFrame.Registered (ByteWrite)
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

open Arm64
open Quic.StreamAdvance.ARM64 (MemoryFrame)

theorem byteWrite (m : Memory) (v : Address) (value : BitVec 8) :
    ByteWrite (bytes m) (bytes (m.write8 v value)) v (UInt8.ofBitVec value) := by
  intro q
  have addr (m : Memory) : bytes m q.toNat = UInt8.ofBitVec (m.read8 q) :=
    Quic.StreamAdvance.ARM64.bytes_address m q
  rw [addr,addr]
  by_cases eq : q = v
  · rw [if_pos eq,eq,TlsAppend.ARM64.readWritten]
  · rw [if_neg eq,TlsAppend.ARM64.readUnchanged _ _ _ _ eq]

theorem byteFrame (m : Memory) {v : Address} (ok : Writable os.profile a.b v) (value : BitVec 8) :
    MemoryFrame (Writable os.profile a.b) m (m.write8 v value) :=
  ⟨fun _ h => TlsAppend.ARM64.readUnchanged _ _ _ _ (fun eq => h (eq.symm ▸ ok)),
    fun _ => Quic.StreamAdvance.ARM64.perm_write8 _ _ _ _,
    fun _ _ => TlsAppend.ARM64.readPermPreserved _ _ _ _ _⟩

end Quic.AppFrames.ARM64
