import Proofs.QuicOnOpenStreamInstalled
import Proofs.QuicAssignIDsGeometry

namespace Quic.OnOpenStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (offset_nat)

variable {b : Buffers} {x : Input} {i : Nat} {m n : Bytes} {p : Profile}
  {q : Address} {l : Load p} {c : Calls p}

theorem Installed.validIDs (h : Installed b x m i) (g : Geometry p b)
    (ext : b.extent = x.extent) :
    AssignIDs.WellFormed (locator x b.state (b.locator p)) (x.pending i) := by
  apply h.prepared.wellFormed _ (subvalid g.scratch g.locator.1) g.stateAlign g.locator.2.2
  rw [← ext]
  exact g.state

theorem Installed.actual (h : Installed b x m i) (g : Geometry p b)
    (ext : b.extent = x.extent) (cap : b.capacity = x.capacity) (v : View b n m) :
    Installed b x n i := by
  refine ⟨h.opened,h.prepared,?_,?_⟩
  · intro j hj
    exact (v.region g.state (by simp) j (by change j < b.extent;omega)).trans (h.state j hj)
  · intro j hj
    exact (v.region g.actions (by simp) j (by change j < b.capacity;omega)).trans (h.actions j hj)

theorem Installed.layout (h : Installed b x m i) (g : Geometry p b)
    (ext : b.extent = x.extent) (staged : wordAt m (b.locator p) = x.offset)
    {read : Address → Address}
    (word : ∀ v : Address, v.toNat + 8 ≤ 2^64 → read v = wordAt m v) :
    AssignIDs.LayoutAgreement (locator x b.state (b.locator p)) (x.pending i) read := by
  apply h.prepared.agreement ((word _ (subvalid g.scratch g.locator.1)).trans staged)
  intro j hj
  have pos := offset_nat g.state (d := j) (w := 8) (by change _ ≤ b.extent;omega) (by decide)
  change (AssignIDs.address b.state j).toNat = b.state.toNat + j at pos
  have fit : b.state.toNat + b.extent ≤ 2^64 := g.state
  rw [word _ (by omega),wordAt,pos,← read_view,h.state.read _ _ hj]

theorem Installed.readIDs (h : Installed b x m i) (g : Geometry p b)
    (ext : b.extent = x.extent) (links : Resolved l c) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry)
    (hit : q ∈ AssignIDs.readAddresses (assignKey p b x i)) :
    inside b.arena q 8 ∨ inside (b.stack p) q 8 := by
  rw [← assign_key links loc caller] at hit
  rcases AssignIDs.readFits c.assign (b.childSP p) (h.validIDs g ext) hit with ram|off
  · left
    change inside ⟨b.state,x.extent⟩ q 8 at ram
    rw [← ext] at ram
    exact ram
  · exact .inr (Geometry.inStack (subinside g.locator.1 off))

theorem Installed.writeIDs (h : Installed b x m i) (g : Geometry p b)
    (ext : b.extent = x.extent) (links : Resolved l c) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry)
    (hit : q ∈ AssignIDs.writeAddresses (assignKey p b x i)) :
    inside b.arena q 8 := by
  rw [← assign_key links loc caller] at hit
  have ram := AssignIDs.writeFits c.assign (b.childSP p) (h.validIDs g ext) hit
  change inside ⟨b.state,x.extent⟩ q 8 at ram
  rw [← ext] at ram
  exact ram

end Quic.OnOpenStream.Registered
