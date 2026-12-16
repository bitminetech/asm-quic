import Proofs.QuicRecordGoneX86
import Proofs.QuicDetectLossRetireLink
import Proofs.QuicDetectLossRetireInput
import Expected.QuicDetectLossX86RetireEnv
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RetireLoad
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {i off : Nat} {item : Expected.Slot}


variable {d : Children l}

variable {y : RetireEnv a d}

theorem RetireStart.stable (h : RetireStart a s i item) : RetireStable a s :=
  h.writes

theorem RetireStart.execute (h : RetireStart a s i item) (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (store : Storage a.input) (lost : retireSlot a.input.x item = true)
    (code : RetireImage a d) (y : RetireEnv a d) :
    ∃ log t, RetireRun y s log t ∧ ∃ b, ∃ ctx : RetireContext a d s b,
      RecordGone.X86_64.Completed b (y.grant ctx h.stable).deploy log t := by
  obtain ⟨b,ctx,resident⟩ := h.make e d valid store lost
  let g := y.grant ctx h.stable
  have ready : RecordGone.X86_64.Ready (d.load .retire) b g.deploy :=
    ⟨h.loaded e code ctx,resident,g.space,g.ack,g.loss⟩
  obtain ⟨log,t,done⟩ := RecordGone.X86_64.total ready
  exact ⟨log,t,⟨b,ctx,h.stable,ready,done.path,done.path.raw ready.loaded done.abi⟩,b,ctx,done⟩

theorem RetireRun.raw {log} (h : RetireRun y s log t) : retireRaw y s t := by
  obtain ⟨b,ctx,v,_,_,run⟩ := h
  exact ⟨b,ctx,v,run⟩

theorem RetireContext.agree {b b' : RecordGone.X86_64.Invocation os}
    (ctx : RetireContext a d s b) (ctx' : RetireContext a d s b')
    (stable : RetireStable a s)
    (raw : RecordGone.X86_64.rawReturn b' (y.grant ctx' stable).deploy t) :
    RecordGone.X86_64.rawReturn b (y.grant ctx stable).deploy t := by
  have init := ctx.initial.trans ctx'.initial.symm
  have caller := ctx.caller.trans ctx'.caller.symm
  have size : b.extent = b'.extent :=
    congrArg RecordGone.Registered.Buffers.extent (ctx.storage.trans ctx'.storage.symm)
  have readable := ctx.readable.trans ctx'.readable.symm
  have writable := ctx.writable.trans ctx'.writable.symm
  have executable := ctx.executable.trans ctx'.executable.symm
  cases b
  cases b'
  cases init
  cases caller
  cases size
  cases readable
  cases writable
  cases executable
  unfold RecordGone.X86_64.rawReturn at raw ⊢
  refine ⟨?_,raw.2⟩
  have steps : RecordGone.X86_64.stepAt _ (y.grant ctx' stable).deploy =
      RecordGone.X86_64.stepAt _ (y.grant ctx stable).deploy := by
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
          exact ⟨place,b,⟨hc.initial,hc.caller,hc.storage,hc.readable,hc.writable,hc.executable⟩,frame,run⟩
  rw [← steps]
  exact raw.1

theorem RetireRun.unique {log} {u : Cpu} (h : RetireRun y s log t)
    (other : retireRaw y s u) : t = u := by
  obtain ⟨b,ctx,stable,ready,_,run⟩ := h
  obtain ⟨b',ctx',_,raw⟩ := other
  obtain ⟨_,done⟩ := RecordGone.X86_64.arbitrary ready run
  exact done.path.unique ready.loaded done.abi (ctx.agree (y := y) ctx' stable raw)

end Quic.DetectLoss.Machine.X86_64
