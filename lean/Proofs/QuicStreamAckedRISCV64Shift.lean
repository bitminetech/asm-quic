import Proofs.QuicStreamAckedRISCV64Moving
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

structure Moving (a : Invocation) (b : Bool) (s : RAMMachine) (r : Interval) : Prop
    extends Launched a (advanceSite b) s where
  state : HasWord s 9 (buffers a).state
  ptr : HasWord s 8 (streamPtr a)
  start : HasWord s 19 r.start
  stop : HasWord s 20 r.stop
  stateArg : HasWord s 10 (buffers a).state
  offsetArg : HasWord s 11 ((buffers a).offsetPtr .linuxRV)

theorem launch_motion (e : Loaded l a) (b : Bool) (h : MovingArgs a b s r) :
    let t := launch (buffers a) (advanceSite b) s
    Steps (buffers a).entry [callEvent (buffers a) (advanceSite b)] s t ∧ Moving a b t r ∧
      View (buffers a) (arena a t) (arena a s) := by
  obtain ⟨step,entered,view⟩ := launch_site e h.toControl _ h.pc h.scratch
  refine ⟨step,⟨entered,?_,?_,?_,?_,?_,?_⟩,view⟩
  · exact launch_word _ _ h.state (by decide) (by decide) (by decide)
  · exact launch_word _ _ h.ptr (by decide) (by decide) (by decide)
  · exact launch_word _ _ h.start (by decide) (by decide) (by decide)
  · exact launch_word _ _ h.stop (by decide) (by decide) (by decide)
  · exact launch_word _ _ h.stateArg (by decide) (by decide) (by decide)
  · exact launch_word _ _ h.offsetArg (by decide) (by decide) (by decide)

def moveLog (p : Buffers) (b : Bool) :=
  localLog (movingTrace p b) ++ localLog [callEvent p (advanceSite b)]

theorem move_run (e : Loaded l a) (d : Children l) {v : Option Interval}
    (h : Staged a s (m,v)) :
    ∃ t, Route a d (moveLog (buffers a) v.isSome) s t ∧
      Moving a v.isSome t (v.getD (input a).incoming) ∧ View (buffers a) (arena a t) m := by
  obtain ⟨u,step,args,same⟩ := moving_run e v.isSome h.1
  obtain ⟨call,ready,view⟩ := launch_motion e v.isSome args
  have safe : ∀ ev ∈ [callEvent (buffers a) (advanceSite v.isSome)], allowed .linuxRV (buffers a) ev := by
    intro ev mem
    rw [List.mem_singleton] at mem
    subst ev
    exact callSafe e.geometry _
  refine ⟨_,Route.append (.straight step (movingSafe e.geometry _)) (.straight call safe),ready,view.trans ?_⟩
  rw [same];exact h.2

end Quic.StreamAcked.RISCV64
