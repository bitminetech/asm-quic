import Proofs.QuicStreamAckedX86Moving
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

structure Moving (a : Invocation os) (b : Bool) (s : Cpu) (r : Interval) : Prop
    extends Launched a (advanceSite b) s where
  ptr : s.regs.rbp = streamPtr a
  start : s.regs.r12 = r.start
  stop : s.regs.r13 = r.stop
  list : s.regs.rbx = streamPtr a + 200
  stateArg : s.regs.rdi = (buffers a).state
  offsetArg : s.regs.rsi = ((buffers a).offsetPtr os.profile)

theorem launch_motion (e : Loaded l a) (targets : Targets (buffers a)) (b : Bool) (h : MovingArgs a b s r) :
    let t := launch (buffers a) (advanceSite b) s
    Steps (buffers a).entry [callEvent (buffers a) (advanceSite b)] s t ∧ Moving a b t r ∧
      View (buffers a) (arena a t) (arena a s) := by
  obtain ⟨step,entered,view⟩ := launch_site e targets h.toControl _ h.pc
  exact ⟨step,⟨entered,h.ptr,h.start,h.stop,h.list,h.stateArg,h.offsetArg⟩,view⟩

def moveLog (p : Buffers) (b : Bool) :=
  localLog (movingTrace p b) ++ localLog [callEvent p (advanceSite b)]

theorem move_run (e : Loaded l a) (targets : Targets (buffers a)) (d : Children l) {v : Option Interval}
    (h : Staged a s (m,v)) :
    ∃ t, Route a d (moveLog (buffers a) v.isSome) s t ∧
      Moving a v.isSome t (v.getD (input a).incoming) ∧ View (buffers a) (arena a t) m := by
  obtain ⟨u,step,args,same⟩ := moving_run e targets v.isSome h.1
  obtain ⟨call,ready,view⟩ := launch_motion e targets v.isSome args
  have safe : ∀ ev ∈ [callEvent (buffers a) (advanceSite v.isSome)], allowed os.profile (buffers a) ev := by
    intro ev mem
    rw [List.mem_singleton] at mem
    subst ev
    exact callSafe e.geometry _
  refine ⟨_,Route.append (.straight step (movingSafe e.geometry _)) (.straight call safe),ready,view.trans ?_⟩
  rw [same];exact h.2

end Quic.StreamAcked.X86_64
