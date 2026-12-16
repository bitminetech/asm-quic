import Proofs.QuicConfirmCompare
import Proofs.QuicConfirmRISCV64Safe
import Proofs.QuicConfirmOutcome
import Expected.QuicConfirmRISCV64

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

open Quic.HeapAlloc (Heap)
open Quic.DiscardSpace.Registered (topology Evolution Topology ValidPayload)
open Quic.DropSpaceRecords (readWord)
set_option maxHeartbeats 600000
variable {z : Deployment l a}

def arg (a : Invocation) := requestBytes (bytes a a.initial) (buffers a)

def Seen (a : Invocation) (d : Children l) (log : DiscardSpace.Machine.RISCV64.History) :=
  ∃ s, Submitted a s ∧ ∃ (i : ActualInput a d s)
    (y : DiscardSpace.Machine.RISCV64.Deployment (d.load .discard) (discardCall a d s i)),
      DiscardSpace.Registered.topology i.heap = DiscardSpace.Registered.topology a.input.heap ∧
      DiscardSpace.Machine.RISCV64.Ready (d.load .discard) (discardCall a d s i) y ∧
      DiscardSpace.Machine.RISCV64.Shown (discardCall a d s i) y log

def ReleaseShown (a : Invocation) (d : Children l)
    (shape : Topology) (off : Nat) (es : List Event) :=
  ∃ s, ∃ h : FreeStart a s, ∃ heap : Heap (arena a s) (buffers a).extent,
    topology heap = shape ∧ freePayload a s = off ∧ ValidPayload heap (freePayload a s) ∧
    es = h.trace d heap

inductive Shown (a : Invocation) (z : Deployment l a) : History → Prop where
  | finish {log shape es} (child : Seen a z.calls log)
      (steps : Evolution (topology a.input.heap) (arena a a.initial) ⟨index a,1⟩ shape)
      (release : ReleaseShown a z.calls shape (readWord (arena a a.initial) (index a+2032)) es) :
      Shown a z [.block (leadTrace a),.discard log,.block (freeTrace a),.release es,.block (clearTrace a)]

structure Completed (a : Invocation) (z : Deployment l a) (log : History) (t : RAMMachine) : Prop where
  path : Checked a z log t
  abi : Returned a t
  result : Outcome a.input (arg a) (arena a t)
  shown : Shown a z log
  limit : count log ≤ budget .linuxRV (arena a a.initial) (arg a)

theorem FreeStart.location (h : FreeStart a s) (e : Loaded l a) :
    place a z (some .tls) s := by
  change s.regs.get? .PC = some (z.calls.load .tls).actualEntry ∧
    linkOf s = some (continuation (z.calls.load .tls))
  rw [destination (bound_calls e _),continuation_eq (bound_calls e _)]
  exact ⟨h.pc,h.link⟩

theorem total (r : Ready l a z) : ∃ log t, Completed a z log t := by
  have e := r.loaded
  obtain ⟨s,path,sub⟩ := lead_run r
  have req := sub.exactRequest e
  obtain ⟨log,v,eff⟩ := sub.toDiscardArgs.effect e r.discard a.input.toLoan
    (confirm_handoff a.input) sub.view req
  obtain ⟨u,issue,h,view,payload⟩ := free_run e (sub.resumed eff)
  obtain ⟨orig,start,top,steps,grant,keep⟩ := tls_loan a.input eff.partition
  let off := readWord (arena a a.initial) (index a+2032)
  have paid : freePayload a u = off := payload.trans eff.returned.tls
  let heap := StreamDropRx.viewHeap orig view
  have valid : ValidPayload heap (freePayload a u) := by
    rw [paid]
    unfold ValidPayload heap
    rw [StreamDropRx.view_allocated]
    exact grant
  obtain ⟨w,release⟩ := h.total e r.release valid
  obtain ⟨t,clear,ret,last⟩ := clear_run e (release.resumed e)
  have before := check_lead e
  have middle := check_free e
  have after := check_clear e
  have site : place a z (some .discard) s := sub.toDiscardArgs.toLaunched.location e
  have call : place a z (some .tls) u := h.location e
  have seen : Seen a z.calls log := by
    obtain ⟨i,y,sh,ready,done⟩ := eff.trace
    exact ⟨s,sub,i,y,sh,ready,done.shown⟩
  have run : Walk a z u [.release (h.trace z.calls heap)] w := by
    refine .release call release.run ?_
    rintro y ⟨es,other⟩
    exact (FreeEffect.unique h e r.release valid release other).2.symm
  refine ⟨[.block (leadTrace a),.discard log,.block (freeTrace a),.release (h.trace z.calls heap),
      .block (clearTrace a)],t,
    Walk.join (Walk.block ⟨path,before.safe⟩)
      (Walk.join (Walk.discard site eff.run eff.unique)
        (Walk.join (Walk.block ⟨issue,middle.safe⟩) (Walk.join run (Walk.block ⟨clear,after.safe⟩)))),
    ret,?_,.finish seen steps ⟨u,h,heap,rfl,paid,valid,rfl⟩,?_⟩
  · have out := (release.effect e).1
    rw [paid] at out
    have freed : DiscardSpace.Same (buffers a).extent (arena a w) (HeapFree.after orig off) :=
      fun i hi => (out i hi).trans (StreamDropRx.viewAfter orig view off i hi)
    exact tls_outcome (raw := arg a) a.input sub.view req eff.reference orig start top keep grant freed last
  · simp only [count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Piece.count]
    have bound (n : Nat) : 22 + ((5528+128*n) + (5 + (2400 + (14 + 0)))) ≤ 8000+128*n := by omega
    exact Nat.le_trans (Nat.add_le_add before.bound (Nat.add_le_add eff.limit
      (Nat.add_le_add middle.bound (Nat.add_le_add release.bound (Nat.add_le_add after.bound (Nat.le_refl 0)))))) (bound _)

theorem arbitrary (r : Ready l a z) (run : rawReturn a z t) :
    ∃ log, Completed a z log t := by
  obtain ⟨log,u,done⟩ := total r
  cases done.path.unique r.loaded done.abi run
  exact ⟨log,done⟩

end Quic.Confirm.Machine.RISCV64
