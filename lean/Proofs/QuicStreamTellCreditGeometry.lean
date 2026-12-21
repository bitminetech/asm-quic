import Expected.QuicStreamTellCredit
import Proofs.QuicStreamTellBranch
import Proofs.QuicStreamTellActionData
import Proofs.QuicStreamTellCounters

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (subvalid submem)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

variable {p : Profile} {l : Load p} {b : Buffers} {calls : Calls p} {q : Request} {s : State}

theorem creditLink (bound : Resolved l calls) :
    (calls (creditSite p)).linkedEntry = StreamCredit.linkedEntry p ∧
    (calls (creditSite p)).linkedCall ∈ StreamCredit.linkedCalls p := by
  obtain ⟨a,c,_⟩ := bound (creditSite p)
  rw [a,c]
  cases p <;> decide +kernel

theorem creditReturn (g : Geometry p b) (loc : Located l calls b) (bound : Resolved l calls)
    (base : l.linkedEntry = (linkMap p).entry) :
    inside (b.code p) (continuation (calls (creditSite p))) (if p.stack = 8 then 1 else 4) := by
  rw [show creditSite p = Call.credit.index p from rfl,Call.credit.afterCall base loc bound]
  apply inside_offset g.code
  · change Call.credit.next p + _ ≤ (fetchImage p).length
    cases p <;> decide +kernel
  · cases p <;> decide

theorem Geometry.creditConfig (g : Geometry p b) : inside b.state (b.arena+16) 192 :=
  inside_offset g.state (d := 16)
    (by change 16+192 ≤ b.extent;have := g.fixed;have := g.conn;have := g.tableEnd;omega) (by decide)

theorem Geometry.nestedScratch (g : Geometry p b) : inside (b.scratch p) (childSP p b) p.stack := by
  have := g.below
  have a := g.fp_nat
  have c := g.stack_nat
  unfold inside childSP
  rw [g.nested_sp]
  simp only [Buffers.scratch,writable,depth] at *
  omega

theorem CreditSpan.geometry (z : CreditSpan p b) (g : Geometry p b) (loc : Located l calls b)
    (bound : Resolved l calls) (base : l.linkedEntry = (linkMap p).entry)
    (ok : StreamCredit.valid q.windows s.credit) :
    StreamCredit.Geometry p (creditKey p b calls q s) := by
  refine ⟨z.valid,subvalid g.state g.streamInside,subvalid g.state g.connInside,
    subvalid g.state g.creditConfig,subvalid g.stack g.childStack,g.streamBaseAligned,
    g.connectionAligned,g.tableAlignment (d := 16) (by decide) (by decide),ok,?_⟩
  let ret := Region.mk (continuation (calls (creditSite p))) (if p.stack = 8 then 1 else 4)
  let stack := Region.mk (childSP p b) p.stack
  have codeR (x) (h : ret.Contains x) := g.codeProtected (submem (creditReturn g loc bound base) h)
  have data {v n} (hit : inside b.state v n) :
      (Region.mk v n).Disjoint (creditCode p b) ∧ (Region.mk v n).Disjoint stack ∧
      (Region.mk v n).Disjoint ret := by
    refine ⟨fun x h j => (z.protectedData x j).1 (submem hit h),?_,
      fun x h j => (codeR x j).1 (submem hit h)⟩
    exact fun x h j => (List.pairwise_cons.mp g.apart).1 _ (by simp) x (submem hit h)
      (submem g.childStack j)
  have c := data g.connInside
  have r := data g.streamInside
  have a := data g.creditConfig
  have between : (creditCode p b).Disjoint stack := fun x h j =>
    (z.protectedData x h).2.2.2 (submem g.nestedScratch j)
  have tail : (creditCode p b).Disjoint ret := fun x h j =>
    z.apart x (submem (creditReturn g loc bound base) j) h
  have last : stack.Disjoint ret := fun x h j => (codeR x j).2.2.2 (submem g.nestedScratch h)
  have ordered {v w : Address} {n m : Nat} (le : w.toNat+m ≤ v.toNat) :
      (Region.mk v n).Disjoint ⟨w,m⟩ := fun _ h j => Nat.not_lt.mpr (Nat.le_trans le h.1) j.2
  have cfg : (b.arena+16).toNat = b.arena.toNat+16 :=
    offset_nat g.state (d := 16) (w := 192)
      (by change 16+192 ≤ b.extent;have := g.fixed;have := g.conn;have := g.tableEnd;omega) (by decide)
  change List.Pairwise Region.Disjoint [⟨b.stream,352⟩,⟨b.connection,2520⟩,⟨b.arena+16,192⟩,
    creditCode p b,stack,ret]
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq]
  have := g.fixed
  have := g.conn
  have := g.slot
  refine ⟨⟨ordered ?_,ordered ?_,r⟩,⟨ordered ?_,c⟩,a,⟨between,tail⟩,last,fun _ h => False.elim h,.nil⟩ <;>
    simp only [g.stream_nat,g.connection_nat]
  all_goals omega

end Quic.StreamTell.Registered
