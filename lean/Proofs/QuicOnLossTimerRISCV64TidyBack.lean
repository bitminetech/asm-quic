import Proofs.QuicOnLossTimerRISCV64TidyFirst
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
variable {r : Ring} {n : Nat} {m : Bytes}

open Quic.RingTidy.RISCV64 (FullScratch ScanScratch)
theorem TidyStart.executeTidy (h : TidyStart a r n m s) (e : Loaded load a) (z : TidyEnv a)
    (c : DetectSaved a s) :
    let es := tidyTrace a.b r n m .linuxRV
    ∃ t, tidyReturn a (a.b.resume .linuxRV 2) es s t ∧
      es.length ≤ 13*n + 15 ∧ Updated a t 110 (trimmedState a.b r n m) := by
  intro es
  have grant := h.admitEntry e z

  obtain ⟨steps,u,t,run,_,pc,_,keep,data,pre,scan,post⟩ :=
    RingTidy.RISCV64.full_with_trace (tidyCall a s) grant
  obtain ⟨fr,bank,view⟩ := h.stored e c keep data
  have dest := pc.trans (congrArg some h.pointers.2.2)
  refine ⟨t,⟨⟨steps,run⟩,dest,fun v hit => tidyFirst e v hit,(h.trace e).symm,⟨u,pre,scan,post⟩⟩,
    tidyCost _ _ _ _,⟨⟨⟨?_,fr.1⟩,?_,bank,fr⟩,view,?_,?_⟩⟩
  · rw [e.caller,← e.entry];exact dest
  · exact (keep .x2 (by unfold FullScratch ScanScratch;decide)).trans h.sp
  · exact (keep .x22 (by unfold FullScratch ScanScratch;decide)).trans c.state
  · exact (keep .x9 (by unfold FullScratch ScanScratch;decide)).trans c.conn

end Quic.OnLossTimer.RISCV64
