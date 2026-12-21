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

def detectArgOffset : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 8
  | .linuxRV => 120
  | _ => 40

def detectArg (p : Profile) (b : Buffers) := cell p b (detectArgOffset p)

def detectSlots (p : Profile) (b : Buffers) (space : Address) (slots : List (Nat × Address)) :=
  (detectArgOffset p+8,space)::(detectArgOffset p,BitVec.ofNat 64 b.conn)::slots

def detectBuffers (p : Profile) (b : Buffers) : DetectLoss.Registered.Buffers :=
  ⟨b.child .detect,b.arena,detectArg p b,childSP p b,b.entry+BitVec.ofNat 64 (Call.detect.next p),b.extent⟩

def detectSite (p : Profile) :=
  (DetectLoss.Registered.linkMap p).incoming[0]'(by cases p <;> decide)

def detectSetup (p : Profile) :=
  let q := detectSite p
  q.1 ++ [(q.2.site,q.2.call ++ q.2.next)]

theorem detectFacts (p : Profile) :
    (callSite (Call.detect.index p)).entry = (DetectLoss.Registered.linkMap p).entry ∧
    (callSite (Call.detect.index p)).edge.site = (detectSite p).2.site ∧
    (detectSetup p).all (included p) = true := by
  cases p <;> exact ⟨rfl,rfl,by decide +kernel⟩

theorem detectLoan (g : Geometry p b) : Loan p b (DetectLoss.Registered.totalSize p) :=
  g.loan (Nat.le_refl _)

theorem detectArgsSpan (g : Geometry p b) : inside (b.scratch p) (detectArg p b) 16 :=
  g.frameWord (off := detectArgOffset p) (by cases p <;> decide) (by decide)

theorem detectCaller (g : Geometry p b) (base : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (resolved : Resolved l calls)
    {read : Address → BitVec 8} (image : readsImage read b.entry (fetchImage p)) :
    DetectLoss.Registered.callerBinding (calls (Call.detect.index p)) (detectBuffers p b) read := by
  obtain ⟨dest,site,parts⟩ := detectFacts p
  obtain ⟨entry,call,_⟩ := resolved (Call.detect.index p)
  refine ⟨entry.trans dest,detectSite p,List.getElem_mem _,call.trans site,?_⟩
  intro op member
  obtain ⟨ok,arena,stack,bytes⟩ :=
    covered g base placed resolved .detect image op (List.all_eq_true.mp parts op member)
  exact ⟨ok,arena,fun _ x => stack _ (submem (detectArgsSpan g) x),
    fun _ x => stack _ ((detectLoan g).mem x),bytes⟩

theorem detectGeometry (g : Geometry p b)
    (text : residentText p b ((detectBuffers p b).code p)) :
    DetectLoss.Registered.Geometry p (detectBuffers p b) := by
  have loan := detectLoan g
  have apart : b.state.Disjoint (b.scratch p) :=
    fun v data st => (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) v data
      (submem (Geometry.scratchStack p b) st)
  refine ⟨⟨g.aligned _ (by simp [detectBuffers]),
    g.cellAlign (d := detectArgOffset p) (by cases p <;> decide) (by cases p <;> decide)⟩,
    loan.space,g.state,(Quic.StreamFree.Registered.subvalid g.scratch (detectArgsSpan g)),loan.valid g,text.1,fun _ x y => apart _ x (submem (detectArgsSpan g) y),
    fun _ x y => apart _ x (loan.mem y),
    loan.separate (d := detectArgOffset p) g (by cases p <;> decide) (by decide),?_,?_⟩
  · intro r mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact fun _ x y => (text.2.2 _ y).1 x
    · exact fun _ x y => (text.2.2 _ y).2 (submem (detectArgsSpan g) x)
    exact fun _ x y => (text.2.2 _ y).2 (loan.mem x)
  · exact text.2.1 _ (g.site (d := Call.detect.next p) (by change _ < (fetchImage p).length;cases p <;> decide +kernel))

end Quic.OnAck.Registered
