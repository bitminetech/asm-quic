import Proofs.QuicStreamOutWriterLink
import Proofs.QuicStreamOutPublic
import Proofs.QuicStreamFrameDecision

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFree.Registered (wordAt)
open Quic.StreamFrame.Registered (HeaderAgreement Informed ReaderLog Decision choose)

variable {p : Profile} {b : Buffers} {layout : WriterMap p} {calls : Calls p}
    {q q' : State} {job : Transfer} {orig m t : Bytes} {header payload : Nat → Prop}

def originalView (b : Buffers) (orig : Bytes) := view b (wordAt orig) (byteView orig)

def frameResult (b : Buffers) (orig : Bytes) (q : State) (job : Transfer) :=
  StreamFrame.reference (request b.q q job.offset job.count job.fin)
    (originalView b orig).metadata (originalView b orig).payload

theorem Loans.original {prior : Word} (loans : Loans b prior header payload)
    (g : Geometry p b) (old : Views prior orig) : Loans b (wordAt orig) header payload := by
  refine ⟨?_,loans.headers,loans.payload⟩
  intro k queue base extent
  exact (loans.borrow g old (now := wordAt orig) (m := orig) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (k := k) queue base extent).provenance

theorem Loans.answer (loans : Loans b (wordAt orig) header payload)
    (g : Geometry p b) (keep : DataKeep p b orig m) :
    StreamFrame.Registered.answer (writer b calls layout q job) m = frameResult b orig q job := by
  exact (loans.transfer g (orig := orig) (fun _ _ => rfl) (now := wordAt m)
    (fun _ _ => rfl) (g.stableArena keep) (writer b calls layout q job) rfl rfl rfl).2

theorem Loans.headersKept (loans : Loans b (wordAt orig) header payload)
    (g : Geometry p b) (keep : DataKeep p b orig m) :
    HeaderAgreement (writer b calls layout q job) m orig header := by
  intro i live
  have bound : i+16 ≤ b.q.arena := live.2.2.2
  have fixed := loans.headers i live.1
  have data := g.stableArena keep
  have old : Views (wordAt orig) orig := fun _ _ => rfl
  have now : Views (wordAt m) m := fun _ _ => rfl
  change StreamRead.metadata (wordAt m) b.arena i = StreamRead.metadata (wordAt orig) b.arena i
  unfold StreamRead.metadata
  rw [data.word g old now (d := i) (by omega) (fun j hj => fixed j (by omega)),
    data.word g old now (d := i+8) bound (fun j hj => by
      rw [Nat.add_assoc];exact fixed _ (by omega))]

theorem sameWriter (h : Same q q') :
    writer b calls layout q job = writer b calls layout q' job := by
  simp only [writer,h.length,h.request_eq b.q]

def WriterTrace {α : Type} (model : StreamRead.Model p)
    (schedule : (w : StreamFrame.Registered.Buffers) → Decision w → α)
    (header : Nat → Prop) (orig : Bytes) (w : StreamFrame.Registered.Buffers) (log : α) (result : StreamFrame.Result) :=
  ∃ m es, HeaderAgreement w m orig header ∧ Informed model w m header es ∧
    StreamFrame.Registered.answer w m = result ∧ log = schedule w (choose w m es)

theorem WriterTrace.paired {α : Type} {model : StreamRead.Model p}
    {schedule : (w : StreamFrame.Registered.Buffers) → Decision w → α}
    {left right : StreamFrame.Registered.Buffers} {x y : α} {uResult vResult : StreamFrame.Result}
    (verified : Equal (StreamRead.requirements model))
    (u : WriterTrace model schedule header orig left x uResult)
    (v : WriterTrace model schedule header t right y vResult)
    (layout : left = right) (agree : HeaderAgreement left orig t header) :
    x = y ∧ StreamFrame.SameOutput left.q uResult vResult := by
  subst right
  obtain ⟨a,es,ha,i,rfl,rfl⟩ := u
  obtain ⟨d,fs,hd,j,rfl,rfl⟩ := v
  have eq : HeaderAgreement left a d header :=
    fun k hit => (ha k hit).trans ((agree k hit).trans (hd k hit).symm)
  obtain ⟨same,answers⟩ := Informed.paired verified i j eq
  exact ⟨congrArg (schedule left) same,answers⟩

end Quic.StreamOut.Registered
