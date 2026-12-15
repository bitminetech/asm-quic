import Proofs.QuicRangesAddRISCV64Equal
import Proofs.QuicStreamLostRISCV64Admit
noncomputable section
namespace Quic.StreamLoss.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open Quic.CrxTouches.Registered (Chain Obs)
open Quic.Put24.Contract (Load)

private theorem observed_kind {pc : Quic.RangesAdd.Registered.Word} {width : Nat} {raw : instruction}
    {s : RAMMachine} {o : Obs}
    (observed : (RangesAdd.RISCV64.observe pc width raw).run s = .ok o s) : o.fetch.kind = .fetch := by
  unfold RangesAdd.RISCV64.observe at observed
  generalize (if pc.toNat % 4 = 0 then 4 else width) = w at observed
  split at observed
  · rw [run_bind] at observed
    split at observed <;> simp at observed
    exact observed.1 ▸ rfl
  · rw [run_bind] at observed
    split at observed <;> simp at observed
    exact observed.1 ▸ rfl
  · cases observed
    rfl

theorem kinds {l : Load .linuxRV} {es : List Obs}
    (run : Chain (RangesAdd.RISCV64.transition l) s es t) :
    ∀ o ∈ es, o.fetch.kind = .fetch := by
  induction run with
  | nil => simp
  | next head _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | tail
    · obtain ⟨_,_,_,_,_,_,_,observed,_⟩ := head
      exact observed_kind observed
    · exact ih o tail

theorem childLength : (RangesAdd.RISCV64.registered).image.length = calleeSize .linuxRV := by
  decide +kernel

end Quic.StreamLoss.RVBody
