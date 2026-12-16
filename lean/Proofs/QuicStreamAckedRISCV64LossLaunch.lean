import Proofs.QuicStreamAckedRISCV64RetryArgs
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

variable {b : Bool} {eng : Engines d (buffers a)}

structure Retrying (a : Invocation) (s : RAMMachine) (r : Interval) : Prop where
  pc : s.regs.get? .PC = some (childEntry (buffers a) .retry)
  sp : HasWord s 2 (frame (buffers a))
  link : HasWord s 1 (linkPC (buffers a) .retry)
  aux : Aux s
  fixed : Fixed a s
  saved : Saved (buffers a) a.initial (key a) (bytes a s)
  writes : MemoryFrame (mutable .linuxRV (buffers a)) (bytes a a.initial) (bytes a s)
  stateArg : HasWord s 10 (streamPtr a)
  requestArg : HasWord s 11 ((buffers a).arg .linuxRV)
  packet : Packed (buffers a) (bytes a s) r 0

theorem launch_retry (e : Loaded l a) (h : LossArgs a s r) :
    let t := launch (buffers a) .retry s
    Steps (buffers a).entry [callEvent (buffers a) .retry] s t ∧ Retrying a t r ∧
      View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  intro t
  obtain ⟨step,f⟩ := launch_run e h.toControl .retry h.pc (dest_aligned e _)
  refine ⟨step,⟨read_put _ _ _,?_,?_,?_,f,h.saved,h.writes,?_,?_,h.packet⟩,fun _ _ => rfl⟩
  · exact launch_word _ _ h.sp (by decide) (by decide) (by decide)
  · change t.regs.get? .x1 = some (linkPC p .retry)
    unfold t launch callStep
    rw [read_put_other _ _ _ _ (by decide : Register.x1 ≠ .PC),read_put]
    rfl
  · exact (((h.aux.putReg _ _).putReg _ _).putReg _ _).putReg _ _
  · exact launch_word _ _ h.stateArg (by decide) (by decide) (by decide)
  · exact launch_word _ _ h.requestArg (by decide) (by decide) (by decide)

def retryLog (p : Buffers) := localLog (retryTrace p) ++ localLog [callEvent p .retry]

theorem retry_run (e : Loaded l a) (d : Children l) (h : Moved a true s r) :
    ∃ t, Route a d (retryLog (buffers a)) s t ∧ Retrying a t r ∧
      View (buffers a) (arena a t) (arena a s) := by
  obtain ⟨u,step,args,first⟩ := retry_args e h
  obtain ⟨call,env,last⟩ := launch_retry e args
  refine ⟨_,Route.append (.straight step (retrySafe e.geometry)) (.straight call ?_),env,last.trans first⟩
  intro ev mem
  rw [List.mem_singleton] at mem
  subst ev
  exact callSafe e.geometry _

end Quic.StreamAcked.RISCV64
