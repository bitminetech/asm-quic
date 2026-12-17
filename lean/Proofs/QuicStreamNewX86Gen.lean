import Proofs.QuicStreamNewX86Lookup
import Proofs.QuicStreamNewPartial

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

theorem Control.read4 {d : Nat} {m : Bytes} (c : Control a m s) (e : Loaded load a)
    (fit : d + 4 ≤ (buffers a).extent) :
    Value.trunc .d (s.mem.readSize .d (ptr (buffers a) d)) =
      BitVec.ofNat 64 (readLE m d 4) := by
  have ok : (ptr (buffers a) d).toNat + 4 ≤ 2^64 := subvalid e.geometry.stateValid (e.geometry.state fit (by decide))
  rw [← c.view.readN e.geometry fit (by decide)]
  have h : readLE (bytes s.mem) (ptr (buffers a) d).toNat 4 = (s.mem.readSize .d (ptr (buffers a) d)).toNat := Quic.HeapFree.X86_64.le32 s.mem _ ok
  rw [Quic.HeapFree.X86_64.read_dword s.mem _ ok,h,BitVec.ofNat_toNat,BitVec.setWidth_eq]

end Quic.StreamNew.X86_64
