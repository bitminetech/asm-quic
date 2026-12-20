import Proofs.QuicAppFramesWriterStep
import Proofs.QuicAppFramesPublic

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.StreamRead (address)

set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {prior now : Word}
    {header payload : Nat → Prop} {job : Stream} {s : State} {calls : Calls p} {layout : WriterMap p}
    {x : Slot} {xs : List Slot} {slots : List (Nat × Address)}

def originalView (b : Buffers) (orig : Bytes) := view b (wordAt orig) (byteView orig)

def Headers (b : Buffers) (m t : Bytes) (pub : Nat → Prop) :=
  ∀ i, pub i → StreamRead.headerFits b.q.arena i →
    StreamRead.metadata (wordAt m) b.arena i = StreamRead.metadata (wordAt t) b.arena i

theorem Loans.original (loans : Loans b prior header payload)
    (g : Geometry p b) (old : Views prior orig) : Loans b (wordAt orig) header payload := by
  refine ⟨?_,loans.headers,loans.payload⟩
  intro src flags ls hx k queue base extent
  let job : Stream := ⟨src,originalView b orig,flags,ls⟩
  exact (loans.borrow g old (now := wordAt orig) (m := orig) (job := job) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (k := k) hx queue base extent).provenance

theorem Loans.headersKept (loans : Loans b (wordAt orig) header payload)
    (g : Geometry p b) (keep : DataKeep p b orig m) : Headers b m orig header := by
  intro i live fit
  have bound : i+16 ≤ b.q.arena := fit.2.2
  have fixed := loans.headers i live
  have data := g.stableArena keep
  have old : Views (wordAt orig) orig := fun _ _ => rfl
  have now : Views (wordAt m) m := fun _ _ => rfl
  unfold StreamRead.metadata
  rw [data.word g old now (d := i) (by omega) (fun j hj => fixed j (by omega)),
    data.word g old now (d := i+8) bound (fun j hj => by
      rw [Nat.add_assoc];exact fixed _ (by omega))]

theorem sameWriter {q' : State} (h : Same s q') {v w : StreamOut.QueueView}
    {src : StreamOut.Source} {f : UInt64} {ls : StreamOut.Losses} :
    writer b calls layout s ⟨src,v,f,ls⟩ = writer b calls layout q' ⟨src,w,f,ls⟩ := by
  simp only [writer,source,State.room,h.conn,h.gate,h.length]

end Quic.AppFrames.Registered
