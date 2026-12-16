import Expected.QuicDiscardSpaceARM64Dispatch
import Proofs.QuicDiscardSpaceARM64Complete

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

variable {os : OS} {l : Load os.profile}

variable {a : Invocation os} {z : Deployment l a} {t : State}

theorem step_unfold : rawStep (buffers a) z.calls = stepAt a z := by
  funext s t
  apply propext
  unfold rawStep stepAt
  apply exists_congr
  intro k
  apply and_congr_right
  intro _
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

theorem return_unfold :
    nestedRaw (buffers a) z.calls a.initial t ↔ rawReturn a z t := by
  unfold nestedRaw rawReturn
  rw [step_unfold]

theorem Completed.firstReturn {log} (done : Completed a z log t) (e : Loaded l a) :
    nestedRaw (buffers a) z.calls a.initial t ∧
      ∀ u, nestedRaw (buffers a) z.calls a.initial u → t = u :=
  ⟨return_unfold.mpr (done.path.raw e done.abi),
    fun _ run => done.path.unique e done.abi (return_unfold.mp run)⟩

end Quic.DiscardSpace.Machine.ARM64
