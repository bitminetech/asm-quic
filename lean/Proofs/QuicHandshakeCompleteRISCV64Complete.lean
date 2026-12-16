import Proofs.QuicHandshakeCompleteCompare
import Proofs.QuicHandshakeCompleteRISCV64Safe
import Proofs.QuicHandshakeCompleteOutcome
import Expected.QuicHandshakeCompleteRISCV64

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l : Load .linuxRV} {d : Children l} {s t : RAMMachine}

set_option maxHeartbeats 480000
variable {z : Deployment l a}

def arg (a : Invocation) := requestBytes (bytes a a.initial) (buffers a)

def Seen (a : Invocation) (d : Children l) (log : DiscardSpace.Machine.RISCV64.History) :=
  ∃ s, Submitted a s ∧ ∃ (i : ActualInput a d s)
    (y : DiscardSpace.Machine.RISCV64.Deployment (d.load .discard) (discardCall a d s i)),
      DiscardSpace.Registered.topology i.heap = DiscardSpace.Registered.topology a.input.heap ∧
      DiscardSpace.Machine.RISCV64.Ready (d.load .discard) (discardCall a d s i) y ∧
      DiscardSpace.Machine.RISCV64.Shown (discardCall a d s i) y log

inductive Shown (a : Invocation) (z : Deployment l a) : History → Prop where
  | client (cl : ¬ Server a) : Shown a z [.block (leadTrace a),.block (finishTrace (buffers a))]
  | server {log} (srv : Server a) (child : Seen a z.calls log) :
      Shown a z [.block (leadTrace a),.block (submitTrace a),.discard log,.block (finishTrace (buffers a))]

structure Completed (a : Invocation) (z : Deployment l a) (log : History) (t : RAMMachine) : Prop where
  path : Checked a z log t
  abi : Returned a t
  result : Outcome a.input (arg a) (arena a t)
  shown : Shown a z log
  limit : count log ≤ budget .linuxRV (arena a a.initial) (arg a)

theorem client_total (r : Ready l a z) (cl : ¬ Server a)
    (path : Steps (buffers a).entry (leadTrace a) a.initial s) (h : Direct a s) :
    ∃ log t, Completed a z log t := by
  have e := r.loaded
  obtain ⟨t,rest,ret,same⟩ := finish_run e h.toControl h.pc
  have before := check_lead e
  have after := check_finish e
  have view : View (buffers a) (arena a t) (activate (arena a a.initial) (index a)) := by
    unfold arena
    rw [same];exact h.view
  refine ⟨[.block (leadTrace a),.block (finishTrace (buffers a))],t,
    Walk.join (Walk.block ⟨path,before.safe⟩) (Walk.block ⟨rest,after.safe⟩),ret,
    client_outcome a.input cl view,.client cl,?_⟩
  have no : ¬ server (arena a a.initial) (DropSpaceRecords.readWord (arg a) 0) := cl
  simp only [budget,if_neg no]
  change (leadTrace a).length + ((finishTrace (buffers a)).length + 0) ≤ 40
  have hb := before.bound
  have ha := after.bound
  omega

set_option maxHeartbeats 280000 in
theorem server_total (r : Ready l a z) (srv : Server a)
    (path : Steps (buffers a).entry (leadTrace a) a.initial s) (h : Prepared a s) :
    ∃ log t, Completed a z log t := by
  have e := r.loaded
  obtain ⟨u,issue,sub⟩ := submit_run e h
  let loan : Handshake (arena a a.initial) (buffers a).extent (index a) := a.input
  have req := sub.exactRequest e
  obtain ⟨log,v,eff⟩ := sub.toDiscardArgs.effect e r.discard (serverLoan loan srv)
    (server_stage loan srv) sub.view req
  obtain ⟨t,rest,ret,same⟩ := finish_run e eff.back eff.pc
  have before := check_lead e
  have middle := check_submit e
  have after := check_finish e
  have site : place a z (some .discard) u := sub.toDiscardArgs.toLaunched.location e
  have seen : Seen a z.calls log := by
    obtain ⟨i,y,heap,ready,done⟩ := eff.trace
    exact ⟨u,sub,i,y,heap.trans (stage_heap loan srv),ready,done.shown⟩
  refine ⟨[.block (leadTrace a),.block (submitTrace a),.discard log,.block (finishTrace (buffers a))],t,
    Walk.join (Walk.block ⟨path,before.safe⟩)
      (Walk.join (Walk.block ⟨issue,middle.safe⟩)
        (Walk.join (Walk.discard site eff.run eff.unique) (Walk.block ⟨rest,after.safe⟩))),
    ret,?_,.server srv seen,?_⟩
  · have eq : arena a t = arena a v := by unfold arena;rw [same]
    rw [eq]
    exact server_outcome a.input srv sub.view req eff.reference eff.returned
  · have top : server (arena a a.initial) (DropSpaceRecords.readWord (arg a) 0) := srv
    simp only [budget,if_pos top]
    simp only [count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Piece.count]
    change (leadTrace a).length + ((submitTrace a).length + (DiscardSpace.Machine.RISCV64.count log +
      ((finishTrace (buffers a)).length + 0))) ≤
      5572 + 128 * (DropSpaceRecords.ring (arena a a.initial) ⟨index a,1⟩).count
    have bound (n : Nat) : 27 + (4 + ((5528+128*n) + (13 + 0))) ≤ 5572+128*n := by omega
    exact Nat.le_trans (Nat.add_le_add before.bound (Nat.add_le_add middle.bound
      (Nat.add_le_add eff.limit (Nat.add_le_add after.bound (Nat.le_refl 0))))) (bound _)

theorem total (r : Ready l a z) : ∃ log t, Completed a z log t := by
  obtain ⟨u,path,route⟩ := lead_run r
  by_cases srv : Server a
  · exact server_total r srv path (route.onServer srv)
  · exact client_total r srv path (route.onClient srv)

theorem arbitrary (r : Ready l a z) (run : rawReturn a z t) :
    ∃ log, Completed a z log t := by
  obtain ⟨log,u,done⟩ := total r
  cases done.path.unique r.loaded done.abi run
  exact ⟨log,done⟩

end Quic.HandshakeComplete.Machine.RISCV64
