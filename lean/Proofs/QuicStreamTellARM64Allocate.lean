import Proofs.QuicStreamTellCosts
import Proofs.QuicStreamTellArguments
import Proofs.QuicStreamTellARM64Pick

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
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
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {kind : Address} {count n : Nat}

def allocateLog (a : Invocation os) (j : NoticeSite) (rest : Children Arm64.State) (count n : Nat) :
    List (Observation (actionChildren a rest).Log) :=
  ((tagLog a.b j).map Observation.step ++ appendLog a j rest count n) ++
    (pickLog os.profile a.b j).map Observation.step

theorem allocateNotice (e : Loaded l a) (z : ActionImage a) (rest : Children Arm64.State)
    (act : Active a s (tagPC j)) (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (space : ActionSpace os.profile slots) (ready : ListReady a.b m count n)
    (length : if j.index.val = 1 then reg s 1 = (BitVec.ofNat 64 n) else n = tagSize j) :
    ∃ t, Route engine os.profile a.b (actionChildren a rest) (allocateLog a j rest count n) s t ∧
      Active a t (handleStart j.handleSite) ∧
      RecordPointer j.handleSite t (actionRecord a.b count) ∧
      Installed os.profile a.b (posted a.b m (tagWord j) count n) (bytes t.mem)
        slots ∧
      (actionTrace a j.index count n).length ≤ 19 + 4 * (n / 8 - 2) ∧
      reg t 22 = reg s 22 ∧
      reg t 23 = reg s 23 ∧
      reg t 24 = reg s 24 ∧
      (j = .data → reg t 21 = reg s 21) := by
  obtain ⟨u,header,active,stored,tag,len,hHead,h22,h23,h24,_⟩ := loadTag e act bank length
  obtain ⟨v,allocate,next,ok,appended,bound,aHead,a22,a23,a24,_⟩ :=
    publishAction e z rest active stored space ready tag len
  obtain ⟨t,pick,done,ptr,output,p22,p23,p24,pHead⟩ :=
    pickRecord (j := j) e next ok appended
  refine ⟨t,?_,done,ptr,output,bound,
    p22.trans (a22.trans h22),
    p23.trans (a23.trans h23),
    p24.trans (a24.trans h24),
    fun jEq => (pHead jEq).trans (aHead.trans hHead)⟩
  exact ((Route.block (c := actionChildren a rest) header (tagScope e j)).append allocate).append
    (.block pick (pickScope e j))

theorem allocateCost (a : Invocation os) (j : NoticeSite) (rest : Children Arm64.State) (count n : Nat)
    (weight : rest.Log → Nat)
    (bound : (actionTrace a j.index count n).length ≤ 19 + 4 * (n / 8 - 2)) :
    cost (Sum.elim List.length weight) (allocateLog a j rest count n) ≤ 32 + 4 * (n / 8 - 2) := by
  have h := appendCost a j rest count n weight bound
  erw [allocateLog,costAppend,costAppend,costSteps,costSteps]
  have hd : (tagLog a.b j).length ≤ 2 := by cases j <;> simp [tagLog]
  have tl : (pickLog os.profile a.b j).length ≤ 5 := by cases j <;> simp [pickLog]
  omega

end Quic.StreamTell.ARM64
