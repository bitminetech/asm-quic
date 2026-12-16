import Proofs.QuicConfirmRISCV64Key
import Proofs.QuicDiscardSpaceRISCV64Visible

noncomputable section
namespace Quic.Confirm.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l : Load .linuxRV} {d : Children l} {s t : RAMMachine}

open Quic.DiscardSpace.Registered (topology Topology Evolution)
set_option maxHeartbeats 420000
variable {b : Invocation} {l' : Load .linuxRV} {z : Deployment l a} {z' : Deployment l' b}

theorem Submitted.childView (e : Loaded l a) (h : Submitted a s) (d : Children l) :
    ChildView (buffers a) (bytes a a.initial) (actual a d s) (bytes a s) := by
  rw [h.toDiscardArgs.layout e d]
  exact ⟨h.view,h.exactRequest e⟩

theorem Seen.equal {i j} (le : Ready l a z) (re : Ready l' b z')
    (same : Agrees a.input b.input)
    (left : Seen a z.calls i) (right : Seen b z'.calls j) : i = j := by
  obtain ⟨s,h,x,y,hx,ready,shown⟩ := left
  obtain ⟨t,g,u,v,hu,other,visible⟩ := right
  have buf : buffers a = buffers b := same.buffers
  have layout : actual a z.calls s = actual b z'.calls t := by
    rw [h.toDiscardArgs.layout le.loaded,g.toDiscardArgs.layout re.loaded]
    unfold discardBuffers
    rw [destination (bound_calls le.loaded _),continuation_eq (bound_calls le.loaded _),
      destination (bound_calls re.loaded _),continuation_eq (bound_calls re.loaded _),buf]
  have eq := child_agrees same x u layout hx hu
    (h.childView le.loaded z.calls) (g.childView re.loaded z'.calls)
  exact DiscardSpace.Machine.RISCV64.Shown.unique ready other eq shown visible

theorem lead_unique (same : Agrees a.input b.input) :
    leadTrace a = leadTrace b ∧ freeTrace a = freeTrace b ∧ clearTrace a = clearTrace b := by
  have buf : buffers a = buffers b := same.buffers
  have key : index a = index b := same.conn
  have cw : conn a = conn b := by
    apply BitVec.eq_of_toNat_eq
    exact (conn_nat _ _).trans (key.trans (conn_nat _ _).symm)
  have ptr : connection a = connection b := by
    change (buffers a).state + conn a = (buffers b).state + conn b
    rw [buf,cw]
  simp only [leadTrace,pointTrace,freeTrace,clearTrace,stageTrace,submitTrace,submitOps,freeOps,buf,ptr,and_self]

theorem shape_unique {u v : Topology} (same : Agrees a.input b.input)
    (left : Evolution (topology a.input.heap) (arena a a.initial) ⟨index a,1⟩ u)
    (right : Evolution (topology b.input.heap) (arena b b.initial) ⟨index b,1⟩ v) : u = v := by
  have eq : index a = index b := same.conn
  rw [← eq] at right
  have flag : DiscardSpace.discarded (arena a a.initial) ⟨index a,1⟩ =
      DiscardSpace.discarded (arena b b.initial) ⟨index a,1⟩ := same.discard.1
  rcases left with ⟨was,l⟩ | ⟨live,mid,tx,rx⟩
  · rcases right with ⟨_,r⟩ | ⟨fresh,_⟩
    · exact l.trans (same.heap.trans r.symm)
    · exact False.elim (Bool.noConfusion (was.symm.trans (flag.trans fresh)))
  · rcases right with ⟨was,_⟩ | ⟨_,next,tx',rx'⟩
    · exact False.elim (Bool.noConfusion (live.symm.trans (flag.trans was)))
    · have data := same.discard.2 live
      have first := DiscardSpace.Machine.RISCV64.transition_unique tx tx' same.heap data.send
      exact DiscardSpace.Machine.RISCV64.transition_unique rx rx' first data.receive

theorem Shown.unique {i j : History} (le : Ready l a z) (re : Ready l' b z')
    (same : Agrees a.input b.input) (left : Shown a z i) (right : Shown b z' j) : i = j := by
  obtain ⟨lead,issue,clear⟩ := lead_unique same
  have buf : buffers a = buffers b := same.buffers
  have ptrs : freeBuffers (buffers a) z.calls = freeBuffers (buffers b) z'.calls := by
    unfold freeBuffers
    rw [destination (bound_calls le.loaded _),continuation_eq (bound_calls le.loaded _),
      destination (bound_calls re.loaded _),continuation_eq (bound_calls re.loaded _),buf]
  cases left with
  | finish child steps release =>
    cases right with
    | finish other next free =>
      have discard := Seen.equal le re same child other
      have shape := shape_unique same steps next
      have tls := ReleaseShown.unique le.loaded re.loaded ptrs release free shape same.tls
      rw [lead,issue,clear,discard,tls]

end Quic.Confirm.Machine.RISCV64
