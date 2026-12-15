import Expected.QuicStreamAdvanceARM64
import Expected.QuicStreamAdvanceModel
import Expected.QuicRangesRemoveARM64Baseline

namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

def removeWidth (b pc : Address) : Nat :=
  4

def removeEvent (base : Address) (e : Quic.RangesRemove.ARM64.Event) : Event :=
  let access := (Quic.RangesRemove.ARM64.registered .linux).data e
  ⟨e.pc,removeWidth base e.pc,match access with
    | none => []
    | some (.read v w) => [(.read,v,w)]
    | some (.write v w) => [(.write,v,w)]⟩

inductive FullSteps (wrapper deletion callee : Address) : List Event → State → State → Prop where
  | stop (s : State) : FullSteps wrapper deletion callee [] s s
  | wrapper {s u t : State} {i : Fin words.length} {events : List Event}
      (pc : s.pc = wrapper + BitVec.ofNat 64 (4 * i.val))
      (step : Step (program wrapper) s u)
      (tail : FullSteps wrapper deletion callee events u t) :
      FullSteps wrapper deletion callee (observe wrapper i.val s :: events) s t
  | callee {s u t : State} {i : Fin Quic.HeapFree.ARM64.words.length} {events : List Event}
      (pc : s.pc = callee + BitVec.ofNat 64 (4 * i.val))
      (step : Step (Quic.HeapFree.ARM64.program callee) s u)
      (tail : FullSteps wrapper deletion callee events u t) :
      FullSteps wrapper deletion callee (Quic.HeapFree.ARM64.observe callee i.val s :: events) s t
  | removal {s u t : State} {i : Fin Quic.RangesRemove.ARM64.words.length} {events : List Event}
      (pc : s.pc = deletion + BitVec.ofNat 64 (4 * i.val))
      (step : Step (Quic.RangesRemove.ARM64.program deletion) s u)
      (tail : FullSteps wrapper deletion callee events u t) :
      FullSteps wrapper deletion callee (removeEvent deletion (Quic.RangesRemove.ARM64.observe deletion s i.val) :: events) s t

end Quic.StreamAdvance.ARM64
