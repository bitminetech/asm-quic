import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64Rejoin

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

variable {layout : WriterMap .linuxRV}

structure Returned (l : Load .linuxRV) (a : Invocation) (q : Quic.StreamOut.State)
    (job : Transfer) (sel : Selector) (ans : StreamFrame.Result) (t : RAMMachine) : Prop where
  active : Active l a t (responsePC sel (reply ans)) (afterFrame a.b q job ans).wire.length
  data : DataView .linuxRV a.b (bytes a a.initial) (bytes a t) (afterFrame a.b q job ans)
  saved : Installed .linuxRV a.b (bytes a t) (bytes a t)
    (requestWords .linuxRV a.b q job ++ dataSlots a)
  count : reply ans = .sent → HasWord t 10 (BitVec.ofNat 64 ans.report.1)

def attemptLog (b : Buffers) (sel : Selector) (kind : Reply) (log : WriterLog) :=
  dispatchLog b log ++ (responseLog b sel kind).map Observation.step

theorem throughAttempt (e : Loaded l a) (z : WriterImage a layout ring)
    (src : Selected l a m q job sel s)
    (data : DataView .linuxRV a.b (bytes a a.initial) m q) (count : job.count < 2^64) :
    let result := frameResult a.b (bytes a a.initial) q job
    ∃ t log, Route engine .linuxRV a.b (writerChild a layout ring)
        (attemptLog a.b sel (reply result) log) s t ∧
      WriterObserved a layout ring q job log ∧
      cost (writerCost .linuxRV) (attemptLog a.b sel (reply result) log) ≤
        24*a.b.q.arena + 8*job.count + 636 ∧
      Returned l a q job sel result t := by
  intro result
  obtain ⟨tag,u,log,dispatch,obs,bound,h⟩ := throughWriter e z src data count
  obtain ⟨t,path,active,same,num⟩ := respond e h rfl
  refine ⟨t,log,dispatch.append (.block path (responseScope e sel _)),obs,?_,
    active,by rw [same];exact h.data,?_,num⟩
  · rw [attemptLog,costAppend,costSteps]
    have total := Nat.add_le_add bound (responseBound a.b sel (reply result))
    exact total
  · rw [same]
    exact h.saved

end Quic.StreamOut.RISCV64
