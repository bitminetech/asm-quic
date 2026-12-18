import Proofs.QuicSegmentAddHandoff
import Proofs.QuicSegmentAddSaving

namespace Quic.SegmentAdd.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (wordAt)

variable {p : Profile} {l : Load p} {c : Calls p} {b : Buffers} {x : Input} {mem m : Bytes}

theorem View.region (h : View b mem m) {r : Region} (valid : r.Valid)
    (which : r = b.input ∨ r = b.arena ∨ r = b.result) :
    Mirror r.size (view mem r.base) (view m r.base) := by
  intro i hi
  have pos := offset_nat valid (d := i) (w := 1) hi (by decide)
  have hit : r.Contains (r.base + BitVec.ofNat 64 i) := by
    unfold Region.Contains
    rw [pos]
    omega
  have atByte := h (r.base + BitVec.ofNat 64 i) (by rcases which with rfl|rfl|rfl <;> simp [hit])
  rw [pos] at atByte
  exact atByte

theorem read_view (m : Bytes) (base : Address) (d n : Nat) :
    readLE (view m base) d n = readLE m (base.toNat+d) n := by
  apply StreamDropRx.readLE_agree
  intro i hi
  simp only [view, Nat.add_assoc]


open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (subvalid)

structure Word (p : Profile) (b : Buffers) (mem : Bytes) (v w : Address) : Prop where
  scope : reads p b v 8
  fit : v.toNat + 8 ≤ 2^64
  align : v.toNat % 8 = 0
  value : wordAt mem v = w

theorem regionWord {r : Region} {v : Address} {d w : Nat} {a : Bytes}
    (ok : r.Valid) (al : r.base.toNat % 8 = 0)
    (permit : ∀ z, inside r z 8 → reads p b z 8)
    (fit : d + 8 ≤ r.size) (align : d % 8 = 0)
    (addr : v = r.base + BitVec.ofNat 64 d)
    (agree : Mirror r.size (view mem r.base) a)
    (value : readLE a d 8 = w) : Word p b mem v (BitVec.ofNat 64 w) := by
  subst v
  have within := inside_offset ok fit (by decide)
  have nat := offset_nat ok fit (by decide)
  refine ⟨permit _ within,subvalid ok within,by omega,?_⟩
  have bytes := StreamDropRx.view_read (original := a) agree fit
  rw [wordAt,nat,← read_view,bytes,value]

theorem View.inputs (h : View b mem m) (g : Geometry p b) (a : Agrees b m x) :
    Mirror b.extent (view mem b.state) x.arena ∧
    Word p b mem b.args (BitVec.ofNat 64 x.request.stream) ∧
    Word p b mem (b.args+8) (BitVec.ofNat 64 x.request.start) ∧
    Word p b mem (b.args+16) (BitVec.ofNat 64 x.request.stop) ∧
    Word p b mem (b.args+24) (BitVec.ofNat 64 x.request.skip) := by
  have same := h.region g.argsValid (.inl rfl)
  have get {v : Address} {d w : Nat} := regionWord (v := v) (d := d) (w := w) (p := p) (b := b) (mem := mem)
    (r := b.input) (a := view m b.args) g.argsValid g.argsAlign (fun _ ok => .inl ok)
  exact ⟨fun i hi => (h.region g.state (by simp) i hi).trans (a.state i hi),
    get (d := 0) (by change _ ≤ 32;decide) (by decide) (by simp [Buffers.input]) same a.stream,
    get (d := 8) (by change _ ≤ 32;decide) (by decide) rfl same a.start,
    get (d := 16) (by change _ ≤ 32;decide) (by decide) rfl same a.stop,
    get (d := 24) (by change _ ≤ 32;decide) (by decide) rfl same a.skip⟩

theorem arenaWord (g : Geometry p b) {d : Nat} {a : Bytes}
    (agree : Mirror b.extent (view mem b.state) a)
    (fit : d + 8 ≤ b.extent) (al : d % 8 = 0) :
    Word p b mem (b.state + BitVec.ofNat 64 d) (BitVec.ofNat 64 (readLE a d 8)) :=
  regionWord g.state g.stateAlign (fun _ ok => .inr (.inr (.inl ok))) fit al rfl agree rfl

end Quic.SegmentAdd.Registered
