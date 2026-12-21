import Proofs.QuicConnTellRISCV64VisitAdmit
import Proofs.QuicConnTellPublic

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


variable {z : VisitLinks .linuxRV} {prior tx later : List Nat} {x : Stream} {xs : List Stream}
    {t : RAMMachine} {log : VisitLog} {top : StreamFree.Shape} {dst : Bytes} {q : Request} {c : Cursor}

/-- The only fields compared across visits are the public callee inputs,
    directory order, transmit chain and heap shape. -/
def VisitSeen (a : Invocation) (z : VisitLinks .linuxRV) (prior : List Nat) (i : Nat)
    (later tx : List Nat) (top : StreamFree.Shape) (req : StreamTell.Request)
    (state : StreamTell.State) (log : VisitLog) : Prop :=
  ∃ s t x xs dst,
    VisitDone a z s prior x xs tx top log t dst ∧ x.index = i ∧ xs.map Stream.index = later ∧
    (StreamTell.Registered.readRequest (z.args a.b a.calls prior x xs) (bytes a s)).mask = req ∧
    (StreamTell.Registered.readState (z.args a.b a.calls prior x xs) (bytes a s) x.queue).mask = state

theorem VisitSeen.pair {other : Invocation} {i : Nat} {req state} {log' : VisitLog}
    (one : VisitSeen a z prior i later tx top req state log)
    (two : VisitSeen other z prior i later tx top req state log')
    (same : a.b = other.b) (links : a.calls = other.calls) : log = log' := by
  obtain ⟨s,t,x,xs,dst,h,idx,ids,request,source⟩ := one
  obtain ⟨u,v,y,ys,dst',h',idx',ids',request',source'⟩ := two
  have buffers : (visitInput a z s prior x xs tx).b = (visitInput other z u prior y ys tx).b := by
    simp only [visitInput,VisitLinks.args,visitor,same,links,idx,idx',ids,ids']
  unfold VisitDone at h h'
  exact StreamTell.RISCV64.pairedRuns buffers rfl rfl rfl
    (request.trans request'.symm) (source.trans source'.symm) h h'

theorem visitSeen (done : VisitDone a z s prior x xs tx top log t dst)
    (stage : Staged .linuxRV a.b (bytes a s) q c x)
    (fields : readStream a.b.layout (localBytes a.b (bytes a s)) x.index x.queue = x) :
    VisitSeen a z prior x.index (xs.map Stream.index) tx top (call q x).mask (prepare c x).mask log := by
  obtain ⟨one,two⟩ := stage.args (ret := visitReturn a.calls) (child := z.child)
    (prior := prior) (xs := xs) fields
  exact ⟨s,t,x,xs,dst,done,rfl,rfl,congrArg StreamTell.Request.mask one,congrArg StreamTell.State.mask two⟩

theorem AtVisit.execute (k : AtVisit a s) (e : Loaded l a) (image : VisitImage a z)
    (rest : Children RAMMachine) {send : Nat → List Nat}
    (src : Walking a.b (bytes a s) q c prior (x::xs) send)
    (stage : Staged .linuxRV a.b (bytes a s) q c x) :
    ∃ log t, Route engine .linuxRV a.b (visitChildren a z rest) [.nested .streamTell (.inl log)] s t ∧
      VisitSeen a z prior x.index (xs.map Stream.index) (send x.index) (StreamFree.shape src.heap)
        (call q x).mask (prepare c x).mask log ∧
      visitWeight log ≤ StreamTell.Registered.executionBudget (z.args a.b a.calls prior x xs) (send x.index) x.queue ∧
      StreamTell.RISCV64.restores (visitInput a z s prior x xs (send x.index)) t ∧
      StreamTell.Registered.Delivery .linuxRV (z.args a.b a.calls prior x xs) (bytes a s) (bytes a t) x.queue (send x.index) ∧
      Nonempty (StepResult .linuxRV a.b (bytes a s) (bytes a t) q c prior x xs send src) ∧
      VisitFrame .linuxRV a.b (bytes a s) (bytes a t) c.count (outcome q c x).count := by
  have en := k.admit e image src stage
  have images := image.images prior x xs (send x.index) s k.fixed
  let input := stage.input (ret := visitReturn a.calls) (child := z.child) src.pending src.valid
  obtain ⟨es,t,dst,done⟩ := StreamTell.RISCV64.complete (a := visitInput a z s prior x xs (send x.index)) input en images
  have ok : VisitDone a z s prior x xs (send x.index) (StreamFree.shape src.heap) es t dst := done
  have run := visitNested rest k.pc en images ok
  have proof := visitSeen ok stage (src.pending.owned x List.mem_cons_self).fields
  have delivered := visitDelivery ok en.geometry
  exact ⟨es,t,run,proof,done.bound,done.result.abi,delivered,src.delivered e.geometry stage delivered⟩

end Quic.ConnTell.RISCV64
