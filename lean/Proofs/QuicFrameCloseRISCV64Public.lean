import Proofs.QuicFrameCloseRISCV64Scope
import Proofs.QuicFrameCloseDecision
noncomputable section
namespace Quic.FrameClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

def Scheduled (a : Invocation) (es : List ConnDrain.Registered.Event) :=
  ∃ r, Quic.ConnDrain.RISCV64.model.publicView r = publicDrain .linuxRV a.b (original a) ∧
    Quic.ConnDrain.RISCV64.model.schedule r es

theorem scheduled (e : Loaded load a) (h : DrainReady a s) {code : Address}
    (value : wordAt (bytes a s) (a.b.peer .linuxRV) = code)
    {es} (w : drainWitness a s t es) : Scheduled a es := by
  refine ⟨(drainState a s),?_,w.2.1.1⟩
  have i := drainInputs e h value
  have life := lifeAtEntry h i
  change ConnDrain.Registered.Public.mk (a.b.timer - Quic.ConnDrain.RISCV64.timerDistance)
    ⟨a.b.timer,a.b.state,a.b.now,a.b.childSP .linuxRV,a.b.drainRet .linuxRV,
      (fun v => mappedBytes (Quic.CloseTimer.RISCV64.view (drainState a s).placement s) v 8) (a.b.now),⟨2,(fun v => mappedBytes (Quic.CloseTimer.RISCV64.view (drainState a s).placement s) v 8) (a.b.state + 2272),
        (fun v => mappedBytes (Quic.CloseTimer.RISCV64.view (drainState a s).placement s) v 8) (a.b.state + 2280),(fun v => mappedBytes (Quic.CloseTimer.RISCV64.view (drainState a s).placement s) v 8) (a.b.state + 2096),0⟩⟩
    (a.b.peer .linuxRV) (Quic.ConnDrain.RISCV64.lifecycle (drainState a s).placement (drainState a s).call) = _
  rw [life,timerAddress e]
  dsimp only
  rw [i.now,i.smooth,i.variance,i.delay]
  rfl

theorem sameSchedule {a b : Invocation} {es fs : List ConnDrain.Registered.Event}
    (ptr : a.b = b.b) (pub : Public .linuxRV a.b (original a) (original b))
    (x : Scheduled a es) (y : Scheduled b fs) : es = fs := by
  obtain ⟨u,hx,tx⟩ := x
  obtain ⟨v,hy,ty⟩ := y
  have same : ConnDrain.Registered.sameTrace Quic.ConnDrain.RISCV64.model :=
    (coverageChecked).2.priorContentsIndependent
  rw [← ptr] at hy
  exact same u v es fs (hx.trans (pub.drain.trans hy.symm)) tx ty

end Quic.FrameClose.RISCV64
