import Proofs.QuicStreamTellCosts
import Proofs.QuicStreamTellArguments
import Proofs.QuicStreamTellX86Pick

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {kind : Address} {count n : Nat}

def allocateLog (a : Invocation os) (j : NoticeSite) (rest : Children Cpu) (count n : Nat) :
    List (Observation (actionChildren a rest).Log) :=
  ((tagLog a.b j).map Observation.step ++ appendLog a j rest count n) ++
    (pickLog os.profile a.b j).map Observation.step

theorem allocateNotice (e : Loaded l a) (z : ActionImage a) (rest : Children Cpu)
    (act : Active a s (tagPC j)) (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (space : ActionSpace os.profile slots) (ready : ListReady a.b m count n)
    (length : if j.index.val = 1 then s.regs.rsi = (BitVec.ofNat 64 n) else n = tagSize j)
    (fresh : j = .data → ∀ d ∈ slots.map Prod.fst, 16+8 ≤ d ∨ d+8 ≤ 16) :
    ∃ t, Route engine os.profile a.b (actionChildren a rest) (allocateLog a j rest count n) s t ∧
      Active a t (handleStart j.handleSite) ∧
      RecordPointer j.handleSite t (actionRecord a.b count) ∧
      Installed os.profile a.b (posted a.b m (tagWord j) count n) (bytes t.mem)
        (pickedSlots j (actionRecord a.b count) slots) ∧
      (actionTrace a j.index count n).length ≤ 19 + 4 * (n / 8 - 2) ∧
      t.regs.r13 = s.regs.r13 ∧
      (j = .data → t.regs.r12 = s.regs.r12) := by
  obtain ⟨u,header,active,stored,tag,len,hHead,h13⟩ := loadTag e act bank length
  obtain ⟨v,allocate,next,ok,appended,bound,aHead,a13⟩ :=
    publishAction e z rest active stored space ready tag len
  obtain ⟨t,pick,done,ptr,output,p13,pHead⟩ :=
    pickRecord (j := j) e next ok appended fresh
  refine ⟨t,?_,done,ptr,output,bound,
    p13.trans (a13.trans h13),
    fun jEq => (pHead jEq).trans (aHead.trans hHead)⟩
  exact ((Route.block (c := actionChildren a rest) header (tagScope e j)).append allocate).append
    (.block pick (pickScope e j))

theorem allocateCost (a : Invocation os) (j : NoticeSite) (rest : Children Cpu) (count n : Nat)
    (weight : rest.Log → Nat)
    (bound : (actionTrace a j.index count n).length ≤ 19 + 4 * (n / 8 - 2)) :
    cost (Sum.elim List.length weight) (allocateLog a j rest count n) ≤ 32 + 4 * (n / 8 - 2) := by
  have h := appendCost a j rest count n weight bound
  erw [allocateLog,costAppend,costAppend,costSteps,costSteps]
  have hd : (tagLog a.b j).length ≤ 2 := by cases j <;> simp [tagLog]
  have tl : (pickLog os.profile a.b j).length ≤ 5 := by cases j <;> simp [pickLog]
  omega

end Quic.StreamTell.X86_64
