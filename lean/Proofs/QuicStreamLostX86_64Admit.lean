import Proofs.QuicStreamLostBounds
import Proofs.QuicStreamLostX86_64Setup
namespace Quic.StreamLoss.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

theorem Launched.layout (h : Launched c s) :
    RangesAdd.X86_64.layout c.d.childLoad s = c.d.b.child os.profile := by
  unfold RangesAdd.X86_64.layout Buffers.child Buffers.resume
  rw [h.list,h.input,h.sp,frameIs,c.d.loaded.target,c.d.childPC,
    show os.profile.callLength = 5 by cases os <;> rfl]
  rfl

theorem Launched.admitted (h : Launched c s) :
    RangesAdd.X86_64.Admitted os.profile c.d.childLoad s := by
  refine ⟨?_,h.pc.trans c.d.loaded.target.symm,h.live,?_,?_,?_,?_⟩
  · rw [h.layout]
    exact c.d.childLinked h.args h.view.code
  · rw [c.d.loaded.target];exact h.view.images.callee
  · intro i hi
    have all : RangesAdd.X86_64.offsets.all (fun j => decide (j < 298)) = true := by decide +kernel
    have bound := of_decide_eq_true (List.all_eq_true.mp all i hi)
    rw [c.d.loaded.target]
    apply c.canonicalAddress (c.d.b.callee os.profile) (by simp)
    have fit := (c.d.valid.loaded (c.d.b.callee os.profile) (by simp)).1
    have lt : i < (c.d.b.callee os.profile).size := by
      change i < calleeSize os.profile
      rw [show calleeSize os.profile = 298 by cases os <;> rfl];exact bound
    exact HeapAlloc.Registered.offset_in fit (a := c.d.b.target)
      (w := (c.d.b.callee os.profile).size) ⟨Nat.le_refl _,Nat.le_refl _⟩ lt
  · rw [h.layout,h.sp];exact h.link
  · rw [h.layout];exact c.canonicalAddress _ (by simp) _ c.d.resumePC

end Quic.StreamLoss.X86_64
