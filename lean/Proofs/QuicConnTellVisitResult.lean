import Expected.QuicConnTellVisitEdit
import Proofs.QuicConnTellVisitBank

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem)
open Quic.StreamTell.Registered (read64At Matches byteRun)
open Quic.StreamDropRx (view_read readLE_bound)

set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

variable {b : Buffers} {p : Profile} {m t : Bytes} {slots : List (Nat × Address)}
    {q : Request} {c : Cursor} {prior : List Nat} {x : Stream} {xs : List Stream}
    {tx : Nat → List Nat} {out : StreamTell.State} {l : Layout}


variable {calls : Calls p} {z : VisitLinks p} {u : Bytes}

structure VisitResult (p : Profile) (b : Buffers) (calls : Calls p) (z : VisitLinks p)
    (m t : Bytes) (q : Request) (c : Cursor) (prior : List Nat) (x : Stream) (xs : List Stream)
    (tx : Nat → List Nat) (src : Walking b m q c prior (x::xs) tx)
    extends StepResult p b m t q c prior x xs tx src where
  edit : VisitEffect p b calls z prior x xs tx q c m t
  keep : ∀ v : Address, ¬ b.state.Contains v → ¬ (b.scratch p).Contains v →
    (v.toNat < b.actions.toNat+16 ∨ b.actions.toNat+24 ≤ v.toNat) →
    (v.toNat < b.actions.toNat+(24+c.count) ∨ b.actions.toNat+(24+(outcome q c x).count) ≤ v.toNat) →
    t v.toNat = m v.toNat

theorem Walking.visitResult (src : Walking b m q c prior (x::xs) tx) (g : Geometry p b)
    (bank : Installed p b m u (visitSlots p b m x.index slots)) (stage : Staged p b u q c x)
    (delivered : StreamTell.Registered.Delivery p (z.args b calls prior x xs) u t x.queue (tx x.index))
    (step : StepResult p b u t q c prior x xs tx (src.installed g bank))
    (fr : VisitFrame p b u t c.count (outcome q c x).count) :
    Nonempty (VisitResult p b calls z m t q c prior x xs tx src) := by
  obtain ⟨one,two⟩ := stage.args (ret := visitReturn calls) (child := z.child)
    (prior := prior) (xs := xs) ((src.installed g bank).pending.owned x List.mem_cons_self).fields
  obtain ⟨dst,edit,last⟩ := delivered.arena
  unfold VisitLinks.args at edit
  rw [one,two] at edit
  exact ⟨⟨⟨step.next,step.shape,step.bytes,step.flag⟩,⟨_,dst,localView g (bank.state g),edit,last⟩,
    fun v h safe a d => (fr.keep v h (.inl safe) a d).trans (bank.outside v safe)⟩⟩

end Quic.ConnTell.Registered
