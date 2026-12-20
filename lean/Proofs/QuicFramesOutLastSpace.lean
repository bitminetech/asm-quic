import Proofs.QuicFramesOutClosing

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


def finalSpace (b : Buffers) : Bool :=
  b.space == 2 || ((b.appKeys &&& 2) == 0 &&
    (b.space == 1 || (b.handshakeKeys &&& 2) == 0 || (b.handshakeKeys &&& 4) != 0))

theorem lastResult (phase : b.phase = 3) (pending : b.flags &&& 512 ≠ 0)
    (fit : 24 ≤ 1184 - b.start) :
    answer b orig = if finalSpace b then
      Update.set (closeData b orig) (b.flags &&& ~~~512) .flags else closeData b orig :=
  closeResult phase pending fit

theorem finalApp (h : b.space = 2) : finalSpace b = true := by
  simp [finalSpace,h]

theorem finalEarly (h : b.space ≠ 2) : finalSpace b =
    (if b.appKeys &&& 2 ≠ 0 then false else
      if b.space = 1 then true else
        if b.handshakeKeys &&& 2 = 0 then true else decide (b.handshakeKeys &&& 4 ≠ 0)) := by
  apply Bool.eq_iff_iff.mpr
  simp [finalSpace,h,or_assoc]


theorem Installed.afterWire (bank : Installed p b m t slots) (g : Geometry p b)
    {xs : List UInt8} (fit : b.start + xs.length ≤ 1184)
    (put : Quic.StreamFrame.Registered.Placed orig m (b.atByte 0) xs)
    {v : Address} (hit : inside b.state v 8) :
    wordAt t v = wordAt orig v :=
  (bank.arenaWord g hit).trans (sameWord g.state hit (fun x hx =>
    g.outsideWire fit put x (g.stateWire x hx)))

end Quic.FramesOut.Registered
