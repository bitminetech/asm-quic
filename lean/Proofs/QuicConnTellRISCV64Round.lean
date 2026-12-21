import Proofs.QuicConnTellRISCV64PrepareVisit
import Proofs.QuicConnTellRISCV64SendVisit
import Proofs.QuicConnTellRISCV64WalkControl
import Proofs.QuicConnTellNoticeState
import Expected.QuicConnTellChain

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


variable {z : VisitLinks .linuxRV} {prior : List Nat} {x : Stream} {xs : List Stream}
    {m : Bytes} {slots : List (Nat × Address)} {tx : Nat → List Nat} {q : Request} {c : Cursor}

abbrev walkChildren (a : Invocation) (z : VisitLinks .linuxRV) :=
  lookupChildren a (visitChildren a z (bottom RAMMachine))

def roundLog (a : Invocation) (z : VisitLinks .linuxRV) (i : Nat) (look : StreamAtLog) (log : VisitLog) : WalkLog :=
  List.append ((indexLog a.b).map Observation.step)
    (List.append (prepareLog a (visitChildren a z (bottom RAMMachine)) i look)
      (List.append (injectLog Sum.inr (sendLog a z (bottom RAMMachine) log))
        ((againLog a.b).map Observation.step)))

private theorem joinRound {as bs cs ds : WalkLog} {n : Nat}
    (a : cost walkWeight as ≤ 2) (b : cost walkWeight bs ≤ 26)
    (c : cost walkWeight cs ≤ 1+n) (d : cost walkWeight ds ≤ 1) :
    cost walkWeight (as ++ (bs ++ (cs ++ ds))) ≤ 30+n :=
  Nat.le_trans (boundAppend a (boundAppend b (boundAppend c d))) (show 2+(26+(1+n+1)) ≤ 30+n by omega)

theorem roundCost (a : Invocation) (z : VisitLinks .linuxRV) {i : Nat} {look : StreamAtLog} {log : VisitLog}
    (small : look.length ≤ 8) {n : Nat} (bound : visitWeight log ≤ n) :
    cost walkWeight (roundLog a z i look log) ≤ 30+n := by
  have h := prepareCost a (visitChildren a z (bottom RAMMachine)) i look (Sum.elim visitWeight Empty.elim) small
  unfold roundLog
  apply joinRound
  · rw [costSteps];exact Nat.le_refl 2
  · exact h
  · exact Nat.add_le_add_left bound 1
  · rw [costSteps];exact Nat.le_refl 1

theorem runRound (e : Loaded l a) (lookup : LookupImage a) (image : VisitImage a z)
    (act : Active l a s 256) (ptr : HasWord s 18 (successor (x::xs)))
    (src : Walking a.b m q c prior (x::xs) tx) (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (fresh : VisitSpace .linuxRV slots) :
    ∃ look log t, Route engine .linuxRV a.b (walkChildren a z) (roundLog a z x.index look log) s t ∧
      Active l a t 256 ∧ HasWord t 18 (successor xs) ∧
      Installed .linuxRV a.b (bytes a t) (bytes a t) slots ∧
      (∃ u v, LookupSeen a u v look) ∧
      VisitSeen a z prior x.index (xs.map Stream.index) (tx x.index) (StreamFree.shape src.heap)
        (call q x).mask (prepare c x).mask log ∧
      cost walkWeight (roundLog a z x.index look log) ≤ 30+visitBudget prior.length x tx ∧
      Nonempty (VisitResult .linuxRV a.b a.calls z m (bytes a t) q c prior x xs tx src) := by
  change HasWord s 18 (StreamFree.word x.index) at ptr
  obtain ⟨u,test,au,pu,eq⟩ := indexStep e act ptr
  rw [if_neg (src.live e.geometry)] at au
  rw [← eq] at bank
  obtain ⟨look,v,prep,av,pv,bv,small,seen⟩ :=
    prepareVisit e lookup (visitChildren a z (bottom RAMMachine)) au pu src bank fresh
  obtain ⟨log,w,sent,aw,pw,bw,view,bound,result⟩ := sendVisit e image (bottom RAMMachine) av pv src bv fresh
  obtain ⟨t,back,at',pt,mem⟩ := againStep e aw pw
  have lift : Route engine .linuxRV a.b (walkChildren a z)
      (injectLog (Sum.inr (α := StreamAtLog)) (sendLog a z (bottom RAMMachine) log)) v w := by
    apply sent.inject
    intro k l h
    rcases List.mem_cons.mp h with h|h
    · cases h
    cases List.mem_singleton.mp h
    exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩
  refine ⟨look,log,t,?_,at',pt,?_,seen,view,roundCost a z small bound,?_⟩
  · exact (Route.block (c := walkChildren a z) test (indexScope e)).append
      (prep.append (lift.append (.block back (againScope e))))
  · rw [mem];exact bw
  · rw [mem];exact result

end Quic.ConnTell.RISCV64
