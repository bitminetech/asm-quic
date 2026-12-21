import Proofs.QuicOnAckRISCV64GoneLoad
import Proofs.QuicRecordGoneRISCV64

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

variable {t : RAMMachine} {y : GoneEnv a}

theorem AtGone.scratch (h : AtGone a m slots v s) (e : Loaded l a) :
    RecordGone.RISCV64.Scratch s := by
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact h.frame.present _ (by decide) (e.registers _ (by decide))

theorem AtGone.execute (h : AtGone a m slots v s) (e : Loaded l a)
    (data : ∃ input : RecordGone.Registered.Input (bytes a s) (goneBuffers .linuxRV a.b),
      RecordGone.Registered.Resident input)
    (code : GoneImage a) (y : GoneEnv a) :
    ∃ log t, GoneRun y s log t ∧ ∃ b, ∃ ctx : GoneContext a s b,
      RecordGone.RISCV64.Completed b (y.grant ctx h.stable).deploy log t := by
  obtain ⟨b,ctx,resident⟩ := h.make e data
  let g := y.grant ctx h.stable
  have ready : RecordGone.RISCV64.Ready (a.calls (Call.retire.index .linuxRV)) b g.deploy :=
    ⟨h.loaded e code ctx,resident,by rw [ctx.initial];exact h.scratch e,g.ack,g.loss⟩
  obtain ⟨log,t,done⟩ := RecordGone.RISCV64.total ready
  exact ⟨log,t,⟨b,ctx,h.stable,ready,done.path,done.path.raw ready.loaded done.abi⟩,b,ctx,done⟩

theorem GoneRun.raw {log} (h : GoneRun y s log t) : goneRaw y s t := by
  obtain ⟨b,ctx,v,_,_,run⟩ := h
  exact ⟨b,ctx,v,run⟩

theorem GoneContext.agree {b b' : RecordGone.RISCV64.Invocation}
    (ctx : GoneContext a s b) (ctx' : GoneContext a s b')
    (stable : GoneStable a s)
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

theorem GoneRun.unique {log} {u : RAMMachine} (h : GoneRun y s log t)
    (other : goneRaw y s u) : t = u := by
  obtain ⟨b,ctx,stable,ready,_,run⟩ := h
  obtain ⟨b',ctx',_,raw⟩ := other
  obtain ⟨_,done⟩ := RecordGone.RISCV64.arbitrary ready run
  exact done.path.unique ready.loaded done.abi (ctx.agree (y := y) ctx' stable raw)

end Quic.OnAck.RISCV64
