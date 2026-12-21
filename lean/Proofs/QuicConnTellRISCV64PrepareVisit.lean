import Proofs.QuicConnTellRISCV64FindSlot
import Proofs.QuicConnTellRISCV64VisitSetup
import Proofs.QuicConnTellCosts

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


variable {prior : List Nat} {x : Stream} {xs : List Stream} {m : Bytes}
    {slots : List (Nat × Address)} {tx : Nat → List Nat} {q : Request} {c : Cursor}

def stageLog (a : Invocation) (i : Nat) :=
  nextSlotLog a.b i ++ (saveOffsetLog a.b ++ (saveReserveLog a.b ++ visitSetupLog a.b))

def prepareLog (a : Invocation) (rest : Children RAMMachine) (i : Nat) (log : StreamAtLog) :
    List (Observation (lookupChildren a rest).Log) :=
  lookupLog a rest log ++ (stageLog a i).map Observation.step

theorem prepareVisit (e : Loaded l a) (image : LookupImage a) (rest : Children RAMMachine)
    (act : Active l a s 262) (ptr : HasWord s 18 (StreamFree.word x.index))
    (src : Walking a.b m q c prior (x::xs) tx) (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (fresh : VisitSpace .linuxRV slots) :
    ∃ log t, Route engine .linuxRV a.b (lookupChildren a rest) (prepareLog a rest x.index log) s t ∧
      VisitArgs l a t ∧ HasWord t 18 (successor xs) ∧
      Installed .linuxRV a.b m (bytes a t) (visitSlots .linuxRV a.b m x.index slots) ∧
      log.length ≤ 8 ∧ ∃ u v, LookupSeen a u v log := by
  obtain ⟨log,v,lookup,av,bv,bound,seen⟩ := findSlot e image rest act ptr src bank fresh
  have data := src.slot e.geometry bv
  obtain ⟨w,p1,aw,next,eq⟩ := nextSlot e av bv data
  rw [← eq] at bv
  obtain ⟨y,p2,ay,ny,by'⟩ := saveOffset e aw next bv fresh
  obtain ⟨z,p3,az,nz,bz⟩ := saveReserve e ay ny by' fresh
  obtain ⟨t,p4,args,nt,mem⟩ := setupVisit e az nz
  obtain ⟨u,checked⟩ := seen
  refine ⟨log,t,lookup.append (.block (p1.append (p2.append (p3.append p4))) ?_),args,nt,?_,bound,u,v,checked⟩
  · exact (nextSlotScope e data).append ((saveOffsetScope e).append
      ((saveReserveScope e).append (visitSetupScope e)))
  · rw [mem];exact bz

theorem prepareCost (a : Invocation) (rest : Children RAMMachine)
    (i : Nat) (log : StreamAtLog) (count : rest.Log → Nat) (bound : log.length ≤ 8) :
    cost (Sum.elim List.length count) (prepareLog a rest i log) ≤ 26 := by
  have h := lookupCost a rest log count bound
  have len : (stageLog a i).length ≤ 12 := by change 11 ≤ 12;decide
  unfold prepareLog
  erw [costAppend,costSteps]
  exact Nat.add_le_add h len

end Quic.ConnTell.RISCV64
