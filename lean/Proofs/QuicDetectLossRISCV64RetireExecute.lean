import Proofs.QuicRecordGoneRISCV64
import Proofs.QuicDetectLossRetireLink
import Proofs.QuicDetectLossRetireInput
import Expected.QuicDetectLossRISCV64RetireEnv
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RetireLoad
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}


variable {d : Children l}

variable {y : RetireEnv a d}

theorem RetireStart.stable (h : RetireStart a s i item) : RetireStable a s :=
  h.fixed

theorem RetireStart.execute (h : RetireStart a s i item) (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (store : Storage a.input) (lost : retireSlot a.input.x item = true)
    (code : RetireImage a d) (y : RetireEnv a d) :
    ∃ log t, RetireRun y s log t ∧ ∃ b, ∃ ctx : RetireContext a d s b,
      RecordGone.RISCV64.Completed b (y.grant ctx h.stable).deploy log t := by
  obtain ⟨b,ctx,resident⟩ := h.make e d valid store lost
  let g := y.grant ctx h.stable
  have ready : RecordGone.RISCV64.Ready (d.load .retire) b g.deploy :=
    ⟨h.loaded e code ctx,resident,by rw [ctx.initial];exact h.scratch,g.ack,g.loss⟩
  obtain ⟨log,t,done⟩ := RecordGone.RISCV64.total ready
  exact ⟨log,t,⟨b,ctx,h.stable,ready,done.path,done.path.raw ready.loaded done.abi⟩,b,ctx,done⟩

theorem RetireRun.raw {log} (h : RetireRun y s log t) : retireRaw y s t := by
  obtain ⟨b,ctx,v,_,_,run⟩ := h
  exact ⟨b,ctx,v,run⟩

theorem RetireContext.agree {b b' : RecordGone.RISCV64.Invocation}
    (ctx : RetireContext a d s b) (ctx' : RetireContext a d s b')
    (stable : RetireStable a s)
    (raw : RecordGone.RISCV64.rawReturn b' (y.grant ctx' stable).deploy t) :
    RecordGone.RISCV64.rawReturn b (y.grant ctx stable).deploy t := by
  have init := ctx.initial.trans ctx'.initial.symm
  have caller := ctx.caller.trans ctx'.caller.symm
  have size : b.extent = b'.extent :=
    congrArg RecordGone.Registered.Buffers.extent (ctx.storage.trans ctx'.storage.symm)
  have phys := ctx.physical.trans ctx'.physical.symm
  have foot := ctx.footprint.trans ctx'.footprint.symm
  cases b
  cases b'
  cases init
  cases caller
  cases size
  cases phys
  cases foot
  unfold RecordGone.RISCV64.rawReturn at raw ⊢
  refine ⟨?_,raw.2⟩
  have steps : RecordGone.RISCV64.stepAt _ (y.grant ctx' stable).deploy =
      RecordGone.RISCV64.stepAt _ (y.grant ctx stable).deploy := by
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
          exact ⟨place,b,⟨hc.initial,hc.caller,hc.storage,hc.physical,hc.footprint⟩,
            ⟨frame.1,frame.2,frame.retains⟩,run⟩
  rw [← steps]
  exact raw.1

theorem RetireRun.unique {log} {u : RAMMachine} (h : RetireRun y s log t)
    (other : retireRaw y s u) : t = u := by
  obtain ⟨b,ctx,stable,ready,_,run⟩ := h
  obtain ⟨b',ctx',_,raw⟩ := other
  obtain ⟨_,done⟩ := RecordGone.RISCV64.arbitrary ready run
  exact done.path.unique ready.loaded done.abi (ctx.agree (y := y) ctx' stable raw)

end Quic.DetectLoss.Machine.RISCV64
