import Proofs.QuicStreamLostBounds
import Proofs.QuicStreamLostARM64Setup
namespace Quic.StreamLoss.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

theorem Launched.layout (h : Launched c s) :
    RangesAdd.ARM64.layout c.d.childLoad s = c.d.b.child os.profile := by
  have stack : s.sp = (c.d.b.frame os.profile).base := by rw [frameIs];exact h.ready.sp
  unfold RangesAdd.ARM64.layout Buffers.child Buffers.resume
  rw [show RangesAdd.ARM64.reg s 0 = _ from h.list,show RangesAdd.ARM64.reg s 1 = _ from h.input,
    stack,c.d.loaded.target,c.d.childPC,show os.profile.callLength = 4 by cases os <;> rfl]
  rfl

theorem Launched.admitted (h : Launched c s) :
    RangesAdd.ARM64.Admitted os.profile c.d.childLoad s := by
  have size := c.d.childBytes (n := RangesAdd.ARM64.memoryBytes s.mem) h.args
  have grant := h.ready.permission
  refine ⟨?_,h.pc.trans c.d.loaded.target.symm,h.ready.live,?_,?_,?_,?_,?_,?_⟩
  · rw [h.layout]
    exact c.d.childLinked h.args h.ready.view.code
  · rw [c.d.loaded.target];exact grant.callee
  · rw [h.layout]
    intro i w bound
    rw [RangesAdd.Registered.listLoan,size] at bound
    exact grant.ramRead _ _ (c.d.listRoom bound).2
  · rw [h.layout]
    intro i w bound
    rw [RangesAdd.Registered.listLoan,size] at bound
    exact grant.ramWrite _ _ (c.d.listRoom bound).2
  · rw [h.layout]
    intro i w bound
    have fit := (c.d.inputRoom (i := i) (w := w) bound).2
    rw [frameIs] at fit
    exact grant.stackRead _ _ fit
  · rw [h.layout];exact h.link
  · rw [h.layout]
    change (c.d.b.resume os.profile).toNat % 4 = 0
    rw [(destination c).2]
    exact (grant.caller ⟨29,by decide⟩).1

end Quic.StreamLoss.ARM64
