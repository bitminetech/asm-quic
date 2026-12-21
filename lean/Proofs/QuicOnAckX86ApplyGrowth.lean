import Proofs.QuicOnAckX86ResumeGrowth
import Proofs.QuicOnAckGrowthRound

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {row : Receipt} {n : Address}


variable {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence} {v : Address}

def applyGrowthLog (α : Type) (a : Invocation os) (v : Address) (log : GrowthLog) : GrowthTrace α :=
  (clearBatchLog a.b v).map Observation.step ++
  (growthValuesLog a.b v).map Observation.step ++
  (prepareGrowthLog os.profile a.b).map Observation.step ++
  growthRoute α a log ++ (resumeGrowthLog a.b).map Observation.step

theorem applyGrowth (e : Loaded l a) (code : GrowthImage a) (y : GoneEnv a) (env : DetectEnv a)
    (rest : Children Cpu)
    (h : Indexed a q k m u z n s 767)
    (pointer : s.regs.rax = v) (source : s.regs.rcx = row.info)
    (data : RowData a.b u v row) :
    ∃ log t, Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a rest))))))
      (applyGrowthLog rest.Log a v log) s t ∧
      Indexed a q k m (growthEffect a.b (unmark u v row) row (snapshot a.b m)) z n t 704 ∧
      GrowthShown os a.b (growthInput a.b (unmark u v row) row (snapshot a.b m)) log ∧ log.length ≤ 803 := by
  obtain ⟨s₁,erase,h₁,ptr,info⟩ := clearBatch e h pointer source data
  obtain ⟨s₂,values,h₂,sent,size⟩ := growthValues e h₁ ptr info data
  obtain ⟨s₃,prep,act,bank,args⟩ := prepareGrowth (row := row) e h₂ sent size
  obtain ⟨log,w,call,back,shown,bound⟩ :=
    throughGrowth e code y env rest act bank args
  obtain ⟨t,endPath,done⟩ := resumeGrowth e back
  exact ⟨log,t,.append (.append (.append (.append
    (.block erase (clearBatchScope e data)) (.block values (growthValuesScope e data)))
    (.block prep (prepareGrowthScope e))) call) (.block endPath (resumeGrowthScope e)),done,shown,bound⟩

end Quic.OnAck.X86_64
