import Expected.QuicDiscardSpaceX86Dispatch
import Proofs.QuicDiscardSpaceX86Complete

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

variable {os : OS} {l : Load os.profile}

variable {a : Invocation os} {z : Deployment l a} {t : Cpu}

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

end Quic.DiscardSpace.Machine.X86_64
