import Proofs.QuicStreamTellCosts
import Proofs.QuicStreamTellArguments
import Proofs.QuicStreamTellRISCV64Pick

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {kind : Address} {count n : Nat}

def allocateLog (a : Invocation) (j : NoticeSite) (rest : Children RAMMachine) (count n : Nat) :
    List (Observation (actionChildren a rest).Log) :=
  ((tagLog a.b j).map Observation.step ++ appendLog a j rest count n) ++
    (pickLog a.b j).map Observation.step

theorem allocateNotice (e : Loaded l a) (z : ActionImage a) (rest : Children RAMMachine)
    (act : Active l a s (tagPC j)) (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (space : ActionSpace .linuxRV slots) (ready : ListReady a.b m count n)
    (length : if j.index.val = 1 then HasWord s 11 (BitVec.ofNat 64 n) else n = tagSize j) :
    ∃ t, Route engine .linuxRV a.b (actionChildren a rest) (allocateLog a j rest count n) s t ∧
      Active l a t (handleStart j.handleSite) ∧
      RecordPointer j.handleSite t (actionRecord a.b count) ∧
      Installed .linuxRV a.b (posted a.b m (tagWord j) count n) (bytes a t)
        slots ∧
      (actionTrace a j.index count n).length ≤ 19 + 4 * (n / 8 - 2) ∧
      (∀ v, HasWord s 20 v → HasWord t 20 v) ∧
      (∀ v, HasWord s 21 v → HasWord t 21 v) ∧
      (∀ v, HasWord s 22 v → HasWord t 22 v) ∧
      (j = .data → ∀ v, HasWord s 19 v → HasWord t 19 v) := by
  obtain ⟨u,header,active,stored,tag,len,hHead,h20,h21,h22,_⟩ := loadTag e act bank length
  obtain ⟨v,allocate,next,ok,appended,bound,aHead,a20,a21,a22,_⟩ :=
    publishAction e z rest active stored space ready tag len
  obtain ⟨t,pick,done,ptr,output,p20,p21,p22,pHead⟩ :=
    pickRecord (j := j) e next ok appended
  refine ⟨t,?_,done,ptr,output,bound,
    fun v src => p20 v (a20 v (h20 v src)),
    fun v src => p21 v (a21 v (h21 v src)),
    fun v src => p22 v (a22 v (h22 v src)),
    fun jEq v src => pHead jEq v (aHead v (hHead v src))⟩
  exact ((Route.block (c := actionChildren a rest) header (tagScope e j)).append allocate).append
    (.block pick (pickScope e j))

theorem allocateCost (a : Invocation) (j : NoticeSite) (rest : Children RAMMachine) (count n : Nat)
    (weight : rest.Log → Nat)
    (bound : (actionTrace a j.index count n).length ≤ 19 + 4 * (n / 8 - 2)) :
    cost (Sum.elim List.length weight) (allocateLog a j rest count n) ≤ 32 + 4 * (n / 8 - 2) := by
  have h := appendCost a j rest count n weight bound
  erw [allocateLog,costAppend,costAppend,costSteps,costSteps]
  have hd : (tagLog a.b j).length ≤ 2 := by cases j <;> simp [tagLog]
  have tl : (pickLog a.b j).length ≤ 5 := by cases j <;> simp [pickLog]
  omega

end Quic.StreamTell.RISCV64
