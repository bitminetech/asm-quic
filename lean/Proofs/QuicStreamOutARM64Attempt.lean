import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64Rejoin

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

variable {layout : WriterMap os.profile}

structure Returned (a : Invocation os) (q : Quic.StreamOut.State)
    (job : Transfer) (sel : Selector) (ans : StreamFrame.Result) (t : Arm64.State) : Prop where
  active : Active a t (responsePC sel (reply ans)) (afterFrame a.b q job ans).wire.length
  data : DataView os.profile a.b (bytes a.initial.mem) (bytes t.mem) (afterFrame a.b q job ans)
  saved : Installed os.profile a.b (bytes t.mem) (bytes t.mem)
    (requestWords os.profile a.b q job ++ dataSlots a)
  count : reply ans = .sent → reg t 0 = BitVec.ofNat 64 ans.report.1

def attemptLog (p : Profile) (b : Buffers) (sel : Selector) (kind : Reply) (log : WriterLog) :=
  dispatchLog p b log ++ (responseLog p b sel kind).map Observation.step

theorem throughAttempt (e : Loaded l a) (z : WriterImage a layout ring)
    (src : Selected a m q job sel s)
    (data : DataView os.profile a.b (bytes a.initial.mem) m q) (count : job.count < 2^64) :
    let result := frameResult a.b (bytes a.initial.mem) q job
    ∃ t log, Route engine os.profile a.b (writerChild a layout ring)
        (attemptLog os.profile a.b sel (reply result) log) s t ∧
      WriterObserved a layout ring q job log ∧
      cost (writerCost os.profile) (attemptLog os.profile a.b sel (reply result) log) ≤
        24*a.b.q.arena + 8*job.count + 636 ∧
      Returned a q job sel result t := by
  intro result
  obtain ⟨tag,u,log,dispatch,obs,bound,h⟩ := throughWriter e z src data count
  obtain ⟨t,path,active,same,num⟩ := respond e h rfl
  refine ⟨t,log,dispatch.append (.block path (responseScope e sel _)),obs,?_,
    active,by rw [same];exact h.data,?_,num⟩
  · rw [attemptLog,costAppend,costSteps]
    have total := Nat.add_le_add bound (responseBound os.profile a.b sel (reply result))
    exact total
  · rw [same]
    exact h.saved

end Quic.StreamOut.ARM64
