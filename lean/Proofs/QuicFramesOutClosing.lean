import Proofs.QuicFramesOutUpdate
import Proofs.QuicFramesOutExtend

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}


def closeWire (b : Buffers) (orig : Bytes) := closeBytes (readRequest b orig) b.flags

def closeData (b : Buffers) (orig : Bytes) :=
  extend (initial b (byteView orig)) (closeWire b orig)

theorem closeResult (phase : b.phase = 3) (pending : b.flags &&& 512 ≠ 0)
    (fit : 24 ≤ 1184 - b.start) :
    answer b orig = if lastClose (readRequest b orig) then
      Update.set (closeData b orig) (b.flags &&& ~~~512) .flags else closeData b orig := by
  change reference (readRequest b orig) (initial b (byteView orig)) = _
  rw [reference,if_pos (show (readRequest b orig).phase = 3 from phase),closing,
    if_pos (And.intro (show (initial b (byteView orig)).app.flags &&& 512 ≠ 0 from pending) (show 24 ≤ (initial b (byteView orig)).room (readRequest b orig)
      from fit))]
  cases lastClose (readRequest b orig) <;> rfl

theorem earlyWire (app : b.flags &&& 1024 ≠ 0) (early : b.space ≠ 2) :
    closeWire b orig = fallback := fallbackBytes _ b.flags app early

end Quic.FramesOut.Registered
