import Proofs.QuicOnAckSite
import Proofs.QuicOnAckLoan

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem readsImage)
open Quic.Put24.Contract (Profile Load)

set_option maxHeartbeats 8000000
set_option maxRecDepth 50000

variable {p : Profile} {b : Buffers} {calls : Calls p} {l : Load p}

def goneSite (p : Profile) :=
  (RecordGone.Registered.linkMap p).incoming[0]'(by cases p <;> decide)

def goneSetup (p : Profile) :=
  let q := goneSite p
  q.1 ++ [(q.2.site,q.2.call ++ q.2.next)]

theorem goneFacts (p : Profile) :
    (callSite (Call.retire.index p)).entry = (RecordGone.Registered.linkMap p).entry ∧
    (callSite (Call.retire.index p)).edge.site = (goneSite p).2.site ∧
    (goneSetup p).all (included p) = true := by
  cases p <;> exact ⟨rfl,rfl,by decide +kernel⟩

theorem goneLoan (g : Geometry p b) : Loan p b (RecordGone.Registered.totalSize p) :=
  g.loan (by unfold DetectLoss.Registered.totalSize;omega)

theorem goneArgsSpan (g : Geometry p b) : inside (b.scratch p) (recordIn p b) 24 :=
  g.frameWord (off := recordInOffset p) (by cases p <;> decide) (by decide)

theorem goneCaller (g : Geometry p b) (base : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (resolved : Resolved l calls)
    {read : Address → BitVec 8} (image : readsImage read b.entry (fetchImage p)) :
    RecordGone.Registered.callerBinding (calls (Call.retire.index p)) (goneBuffers p b) read := by
  obtain ⟨dest,site,parts⟩ := goneFacts p
  obtain ⟨entry,call,_⟩ := resolved (Call.retire.index p)
  refine ⟨entry.trans dest,goneSite p,List.getElem_mem _,call.trans site,?_⟩
  intro op member
  obtain ⟨ok,arena,stack,bytes⟩ :=
    covered g base placed resolved .retire image op (List.all_eq_true.mp parts op member)
  exact ⟨ok,arena,fun _ x => stack _ (submem (goneArgsSpan g) x),
    fun _ x => stack _ ((goneLoan g).mem x),bytes⟩

theorem goneGeometry (g : Geometry p b)
    (text : residentText p b ((goneBuffers p b).code p)) :
    RecordGone.Registered.Geometry p (goneBuffers p b) := by
  have loan := goneLoan g
  have apart : b.state.Disjoint (b.scratch p) :=
    fun v data st => (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) v data
      (submem (Geometry.scratchStack p b) st)
  refine ⟨⟨g.aligned _ (by simp [goneBuffers]),
    g.cellAlign (d := recordInOffset p) (by cases p <;> decide) (by cases p <;> decide)⟩,
    loan.space,g.state,recordInValid g,loan.valid g,text.1,fun _ x y => apart _ x (submem (goneArgsSpan g) y),
    fun _ x y => apart _ x (loan.mem y),
    loan.separate (d := recordInOffset p) g (by cases p <;> decide) (by decide),?_,?_⟩
  · intro r mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact fun _ x y => (text.2.2 _ y).1 x
    · exact fun _ x y => (text.2.2 _ y).2 (submem (goneArgsSpan g) x)
    exact fun _ x y => (text.2.2 _ y).2 (loan.mem x)
  · exact text.2.1 _ (g.site (d := Call.retire.next p) (by change _ < (fetchImage p).length;cases p <;> decide +kernel))

end Quic.OnAck.Registered
