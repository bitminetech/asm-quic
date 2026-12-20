import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64WriterBack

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


variable {layout : WriterMap os.profile}

def dispatchLog (p : Profile) (b : Buffers) (log : WriterLog) : List (Observation WriterLog) :=
  (setupWriterLog p b).map Observation.step ++ [.nested .frame log]

theorem throughWriter (e : Loaded l a) (z : WriterImage a layout ring)
    (src : Selected a m q job sel s)
    (data : DataView os.profile a.b (bytes a.initial.mem) m q) (count : job.count < 2^64) :
    ∃ tag t log, Route engine os.profile a.b (writerChild a layout ring)
        (dispatchLog os.profile a.b log) s t ∧
      WriterObserved a layout ring q job log ∧
      cost (writerCost os.profile) (dispatchLog os.profile a.b log) ≤ 24*a.b.q.arena + 8*job.count + 625 ∧
      Dispatched a q job sel tag (frameResult a.b (bytes a.initial.mem) q job) t := by
  obtain ⟨tag,v,pre,h,path,scope⟩ := prepareWriter e z src data
  obtain ⟨t,log,run,obs,bound,post⟩ := h.run e z data count
  refine ⟨tag,t,log,(Route.block path scope).append run,obs,?_,pre.back e data h post⟩
  have size : (setupWriterLog os.profile a.b).length = 15 := rfl
  rw [dispatchLog,costAppend,costSteps,size]
  change 15 + (writerCost os.profile log + 0) ≤ _
  omega

end Quic.StreamOut.ARM64
