import Expected.QuicOnAckLoan
import Proofs.QuicOnAckGoneArgs

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (subvalid subinside submem readsImage)
open Quic.Put24.Contract (Profile Load)

set_option maxHeartbeats 8000000
set_option maxRecDepth 50000

variable {p : Profile} {b : Buffers} {calls : Calls p} {l : Load p} {n : Nat}

theorem Loan.valid (h : Loan p b n) (g : Geometry p b) : (borrowed p b n).Valid :=
  subvalid g.scratch h.span

theorem Loan.mem (h : Loan p b n) {v : Address} (hit : (borrowed p b n).Contains v) :
    (b.scratch p).Contains v :=
  submem h.span hit

theorem Loan.separate (h : Loan p b n) {d size : Nat} (g : Geometry p b)
    (fit : d+size ≤ frame p) (pos : 0 < size) :
    (Region.mk (cell p b d) size).Disjoint (borrowed p b n) := by
  have eq : (cell p b d).toNat = (b.fp p).toNat + d := offset_nat g.frameValid fit pos
  have lim := h.limit
  intro x hx hy
  change (cell p b d).toNat ≤ x.toNat ∧ _ at hx
  change _ ∧ x.toNat < (borrowed p b n).base.toNat + (n+p.stack) at hy
  omega

def included (p : Profile) (op : Address × List UInt8) : Bool :=
  let off := (op.1 - (linkMap p).entry).toNat
  decide (0 < op.2.length ∧ off + op.2.length ≤ (fetchImage p).length ∧
    ((fetchImage p).drop off).take op.2.length = op.2)

theorem covered (g : Geometry p b) (base : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (resolved : Resolved l calls) (j : Call)
    {read : Address → BitVec 8} (image : readsImage read b.entry (fetchImage p))
    (op : Address × List UInt8) (ok : included p op = true) :
    let pc := op.1 + (calls (j.index p)).slide
    let r := Region.mk pc op.2.length
    r.Valid ∧ b.state.Disjoint r ∧ (b.scratch p).Disjoint r ∧ readsImage read pc op.2 := by
  let off := (op.1 - (linkMap p).entry).toNat
  unfold included at ok
  obtain ⟨pos,fit,exactBytes⟩ := of_decide_eq_true ok
  have pc : op.1 + (calls (j.index p)).slide = b.entry + BitVec.ofNat 64 off := by
    rw [(resolved _).2.2,placed.entry,l.entryIdentity,base]
    unfold off
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    bv_omega
  dsimp only
  rw [pc]
  have hit := inside_offset g.code fit pos
  exact ⟨subvalid g.code hit,fun _ data q => (g.codeProtected (submem hit q)).1 data,
    fun _ loc q => (g.codeProtected (submem hit q)).2 loc,image.part fit exactBytes⟩

end Quic.OnAck.Registered
