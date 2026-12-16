import Expected.QuicRefAckedARM64Image

namespace Quic.RefAcked.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

inductive Steps (wrapper : Address) : List Event → State → State → Prop where
  | stop (s : State) : Steps wrapper [] s s
  | wrapper {s u t : State} {i : Fin words.length} {events : List Event}
      (pc : s.pc = wrapper + BitVec.ofNat 64 (4 * i.val))
      (step : Step (program wrapper) s u)
      (tail : Steps wrapper events u t) :
      Steps wrapper (observe wrapper i.val s :: events) s t

end Quic.RefAcked.ARM64
