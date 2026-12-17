import Proofs.QuicStreamNewARM64Lookup
import Proofs.QuicStreamNewPartial

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

theorem Control.read4 {d : Nat} {m : Bytes} (c : Control a m s) (e : Loaded load a)
    (fit : d + 4 ≤ (buffers a).extent) :
    (s.mem.read32 (ptr (buffers a) d)).setWidth 64 =
      BitVec.ofNat 64 (readLE m d 4) := by
  have ok : (ptr (buffers a) d).toNat + 4 ≤ 2^64 := subvalid e.geometry.stateValid (e.geometry.state fit (by decide))
  rw [← c.view.readN e.geometry fit (by decide)]
  have h : readLE (bytes s.mem) (ptr (buffers a) d).toNat 4 = (s.mem.read32 (ptr (buffers a) d)).toNat := Quic.HeapAlloc.ARM64.le32 s.mem _ ok
  rw [h,BitVec.ofNat_toNat]

end Quic.StreamNew.ARM64
