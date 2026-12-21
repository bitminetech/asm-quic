import Proofs.QuicOnAckRISCV64ResumeGrowth
import Proofs.QuicOnAckGrowthRound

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

variable {slots : List (Nat × Address)} {row : Receipt} {n : Address}


variable {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence} {v : Address}
variable {origin : RAMMachine}

def applyGrowthLog (α : Type) (a : Invocation) (v : Address) (log : GrowthLog) : GrowthTrace α :=
  (clearBatchLog a.b v).map Observation.step ++
  (growthValuesLog a.b v).map Observation.step ++
  (prepareGrowthLog a.b).map Observation.step ++
  growthRoute α a log ++ (resumeGrowthLog a.b).map Observation.step

theorem applyGrowth (e : Loaded l a) (code : GrowthImage a) (y : GoneEnv a) (env : DetectEnv a)
    (rest : Children RAMMachine)
    (h : Indexed (origin := origin) l a q k m u z n s 592)
    (pointer : HasWord s 10 v) (source : HasWord s 5 row.info) (mask : HasWord s 6 134217728)
    (data : RowData a.b u v row) :
    ∃ log nextOrigin t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a rest))))))
      (applyGrowthLog rest.Log a v log) s t ∧
      Indexed (origin := nextOrigin) l a q k m (growthEffect a.b (unmark u v row) row (snapshot a.b m)) z n t 544 ∧
      GrowthShown a.b (growthInput a.b (unmark u v row) row (snapshot a.b m)) log ∧ log.length ≤ 803 := by
  obtain ⟨s₁,erase,h₁,ptr,info⟩ := clearBatch e h pointer source mask data
  obtain ⟨s₂,values,h₂,sent,size⟩ := growthValues e h₁ ptr info data
  obtain ⟨s₃,prep,act,bank,args,index,batch,selected⟩ := prepareGrowth (row := row) e h₂ sent size
  obtain ⟨log,w,call,back,shown,bound⟩ :=
    throughGrowth e code y env rest act bank args index batch selected
  obtain ⟨t,endPath,done⟩ := resumeGrowth e back
  exact ⟨log,w,t,.append (.append (.append (.append
    (.block erase (clearBatchScope e data)) (.block values (growthValuesScope e data)))
    (.block prep (prepareGrowthScope e))) call) (.block endPath (resumeGrowthScope e)),done,shown,bound⟩

end Quic.OnAck.RISCV64
