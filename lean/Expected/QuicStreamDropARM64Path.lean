import Expected.QuicStreamDropWindow
import Expected.QuicStreamDropARM64
import Expected.QuicStreamDropRxARM64
import Expected.QuicHeapFreeARM64

namespace Quic.StreamDrop.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamDrop.Registered

inductive FullSteps (wrapper receiver callee : Address) : List Event → State → State → Prop where
  | stop (s : State) : FullSteps wrapper receiver callee [] s s
  | wrapper {s u t : State} {i : Fin words.length} {events : List Event}
      (pc : s.pc = wrapper + BitVec.ofNat 64 (4 * i.val))
      (step : Step (program wrapper) s u)
      (tail : FullSteps wrapper receiver callee events u t) :
      FullSteps wrapper receiver callee (observe wrapper i.val s :: events) s t
  | callee {s u t : State} {i : Fin Quic.HeapFree.ARM64.words.length} {events : List Event}
      (pc : s.pc = callee + BitVec.ofNat 64 (4 * i.val))
      (step : Step (Quic.HeapFree.ARM64.program callee) s u)
      (tail : FullSteps wrapper receiver callee events u t) :
      FullSteps wrapper receiver callee (Quic.HeapFree.ARM64.observe callee i.val s :: events) s t
  | receiver {s u t : State} {i : Fin StreamDropRx.ARM64.words.length} {events : List Event}
      (pc : s.pc = receiver + BitVec.ofNat 64 (4 * i.val))
      (step : Step (StreamDropRx.ARM64.program receiver) s u)
      (tail : FullSteps wrapper receiver callee events u t) :
      FullSteps wrapper receiver callee (StreamDropRx.ARM64.observe receiver i.val s :: events) s t

end Quic.StreamDrop.ARM64
