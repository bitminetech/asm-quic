import Proofs.QuicOnAckARM64GoneLoad
import Proofs.QuicRecordGoneARM64

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

variable {t : Arm64.State} {y : GoneEnv a}

theorem AtGone.execute (h : AtGone a m slots v s) (e : Loaded l a)
    (data : ∃ input : RecordGone.Registered.Input (bytes s.mem) (goneBuffers os.profile a.b),
      RecordGone.Registered.Resident input)
    (code : GoneImage a) (y : GoneEnv a) :
    ∃ log t, GoneRun y s log t ∧ ∃ b, ∃ ctx : GoneContext a s b,
      RecordGone.ARM64.Completed b (y.grant ctx h.stable).deploy log t := by
  obtain ⟨b,ctx,resident⟩ := h.make e data
  let g := y.grant ctx h.stable
  have ready : RecordGone.ARM64.Ready (a.calls (Call.retire.index os.profile)) b g.deploy :=
    ⟨h.loaded e code ctx,resident,g.space,g.ack,g.loss⟩
  obtain ⟨log,t,done⟩ := RecordGone.ARM64.total ready
  exact ⟨log,t,⟨b,ctx,h.stable,ready,done.path,done.path.raw ready.loaded done.abi⟩,b,ctx,done⟩

theorem GoneRun.raw {log} (h : GoneRun y s log t) : goneRaw y s t := by
  obtain ⟨b,ctx,v,_,_,run⟩ := h
  exact ⟨b,ctx,v,run⟩

theorem GoneContext.agree {b b' : RecordGone.ARM64.Invocation os}
    (ctx : GoneContext a s b) (ctx' : GoneContext a s b')
    (stable : GoneStable a s)
    (raw : RecordGone.ARM64.rawReturn b' (y.grant ctx' stable).deploy t) :
    RecordGone.ARM64.rawReturn b (y.grant ctx stable).deploy t := by
  have init := ctx.initial.trans ctx'.initial.symm
  have caller := ctx.caller.trans ctx'.caller.symm
  have size : b.extent = b'.extent :=
    congrArg RecordGone.Registered.Buffers.extent (ctx.storage.trans ctx'.storage.symm)
  cases b
  cases b'
  cases init
  cases caller
  cases size
  unfold RecordGone.ARM64.rawReturn at raw ⊢
  refine ⟨?_,raw.2⟩
  have steps : RecordGone.ARM64.stepAt _ (y.grant ctx' stable).deploy =
      RecordGone.ARM64.stepAt _ (y.grant ctx stable).deploy := by
    funext u v
    apply propext
    apply exists_congr
    intro k
    cases k with
    | none => rfl
    | some site =>
      cases site with
      | space => rfl
      | ack | loss =>
        constructor <;> rintro ⟨place,b,hc,frame,run⟩ <;>
          exact ⟨place,b,⟨hc.initial,hc.caller,hc.storage⟩,frame,run⟩
  rw [← steps]
  exact raw.1

theorem GoneRun.unique {log} {u : Arm64.State} (h : GoneRun y s log t)
    (other : goneRaw y s u) : t = u := by
  obtain ⟨b,ctx,stable,ready,_,run⟩ := h
  obtain ⟨b',ctx',_,raw⟩ := other
  obtain ⟨_,done⟩ := RecordGone.ARM64.arbitrary ready run
  exact done.path.unique ready.loaded done.abi (ctx.agree (y := y) ctx' stable raw)

end Quic.OnAck.ARM64
