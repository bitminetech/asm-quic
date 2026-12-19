import Proofs.QuicOnLossTimerRISCV64DetectLoaded
import Proofs.QuicDetectLossRISCV64
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
variable {x : DetectLoss.Expected.Input} {r : Ring}

variable {z : DetectEnv a} {b : DetectLoss.Machine.RISCV64.Invocation} {es : DetectLog}

theorem DetectContext.agree {b' : DetectLoss.Machine.RISCV64.Invocation} (ctx : DetectContext a s b)
    (ctx' : DetectContext a s b') (stable : DetectStable a s)
    (raw : DetectLoss.Machine.RISCV64.rawReturn b' (z.grant ctx' stable).deploy t) :
    DetectLoss.Machine.RISCV64.rawReturn b (z.grant ctx stable).deploy t := by
  have init := ctx.initial.trans ctx'.initial.symm
  have caller := ctx.caller.trans ctx'.caller.symm
  have size : b.extent = b'.extent :=
    congrArg DetectLoss.Registered.Buffers.extent (ctx.storage.trans ctx'.storage.symm)
  have phys := ctx.physical.trans ctx'.physical.symm
  have foot := ctx.footprint.trans ctx'.footprint.symm
  cases b
  cases b'
  cases init
  cases caller
  cases size
  cases phys
  cases foot
  unfold DetectLoss.Machine.RISCV64.rawReturn at raw ⊢
  refine ⟨?_,raw.2⟩
  have steps : DetectLoss.Machine.RISCV64.stepAt _ (z.grant ctx' stable).deploy =
      DetectLoss.Machine.RISCV64.stepAt _ (z.grant ctx stable).deploy := by
    funext u v
    apply propext
    apply exists_congr
    intro k
    cases k with
    | none => rfl
    | some site =>
      cases site with
      | space | record | congestion | persistent => rfl
      | retire =>
        constructor <;> rintro ⟨place,v,hc,frame,run⟩ <;>
          exact ⟨place,v,⟨hc.initial,hc.caller,hc.storage,hc.physical,hc.footprint⟩,⟨frame.regs,frame.ram,frame.retains⟩,run⟩
  rw [← steps]
  exact raw.1

theorem DetectRun.unique {v : RAMMachine} (h : DetectRun z s es t)
    (other : detectRaw z s v) : t = v := by
  obtain ⟨b,ctx,stable,ready,run,_⟩ := h
  obtain ⟨b',ctx',_,raw⟩ := other
  obtain ⟨_,done⟩ := DetectLoss.Machine.RISCV64.arbitrary ready run
  exact done.path.unique ready.loaded done.abi (ctx.agree (z := z) ctx' stable raw)

end Quic.OnLossTimer.RISCV64
