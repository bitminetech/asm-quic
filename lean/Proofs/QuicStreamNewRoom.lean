import Proofs.QuicStreamNewSite
import Proofs.QuicStreamNewResult

namespace Quic.StreamNew.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

open Quic.HeapAlloc (Bytes Heap)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.HeapFree.Registered (Event inside Access)

variable {profile : Profile} {p : Buffers} {l : Layout}

/-- Table bounds in bytes, measured against the independently supplied
    extent. No mutable size word authorizes additional memory. -/
structure Room (p : Buffers) (l : Layout) : Prop where
  metadata : 944 ≤ p.extent
  connection : l.base.conn + 2520 ≤ p.extent
  table : l.base.table < p.extent
  extent : l.base.table + l.count * StreamAt.stride ≤ p.extent
  slot : ∀ i < l.count, l.base.slot i + 352 ≤ p.extent

theorem Resources.room {m : Bytes} (a : Resources m p) : Room p a.layout := by
  have b := a.input.bounds
  refine ⟨?_, ?_, a.tableBase, b.extent, fun i ok => (b.slot_fit ok).2.1⟩
  · have := a.tableBase
    simp only [Layout.base, StreamFree.Layout.table, StreamAt.tableOffset] at this
    omega
  · have owner : a.layout.owner < a.layout.connections := b.ownerBound
    have e := a.tableBase
    simp only [Layout.base, StreamFree.Layout.table, StreamAt.tableOffset,
      StreamFree.Layout.conn, ConnAt.tableOffset, ConnAt.slotOffset, ConnAt.stride] at e ⊢
    omega

theorem Geometry.state (g : Geometry profile p) {off w : Nat} (fit : off + w ≤ p.extent)
    (pos : 0 < w) : inside p.stateRegion (p.state + BitVec.ofNat 64 off) w :=
  inside_offset g.stateValid fit pos

theorem Geometry.field (g : Geometry profile p) {off d w : Nat} (fit : off + d + w ≤ p.extent)
    (pos : 0 < w) : inside p.stateRegion (p.state + BitVec.ofNat 64 off + BitVec.ofNat 64 d) w := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact g.state fit pos

theorem Geometry.stackValidWrite (g : Geometry profile p) : (p.stackWrite profile).Valid := by
  have total : (p.stackBase profile).toNat + (stackWritable profile + profile.stack) ≤ 2^64 :=
    g.stackValid
  change (p.stackBase profile).toNat + stackWritable profile ≤ 2^64
  omega

theorem Geometry.frameRead (g : Geometry profile p) {d w : Nat}
    (fit : d + w ≤ stackWritable profile + profile.stack) (pos : 0 < w) :
    inside (p.stackRead profile) (p.stackBase profile + BitVec.ofNat 64 d) w :=
  inside_offset g.stackValid fit pos

theorem Geometry.frameWrite (g : Geometry profile p) {d w : Nat}
    (fit : d + w ≤ stackWritable profile) (pos : 0 < w) :
    inside (p.stackWrite profile) (p.stackBase profile + BitVec.ofNat 64 d) w :=
  inside_offset g.stackValidWrite fit pos

def Permitted (profile : Profile) (p : Buffers) (op : Access × Address × Nat) : Prop :=
  match op with
  | (.read, a, n) =>
    inside p.stateRegion a n ∨ inside p.offsetRegion a n ∨ inside (p.stackRead profile) a n
  | (.write, a, n) => inside p.stateRegion a n ∨ inside (p.stackWrite profile) a n

def Scoped (profile : Profile) (p : Buffers) (es : List Event) :=
  ∀ e ∈ es, inScope profile p e

theorem Scoped.append {xs ys : List Event} (x : Scoped profile p xs)
    (y : Scoped profile p ys) : Scoped profile p (xs ++ ys) :=
  fun e hit => (List.mem_append.mp hit).elim (x e) (y e)

theorem Geometry.event (g : Geometry profile p) (k : Part) {d w : Nat}
    (fit : d + w ≤ (k.region profile p).size) (pos : 0 < w)
    {ops : List (Access × Address × Nat)} (ok : ∀ op ∈ ops, Permitted profile p op) :
    inScope profile p ⟨(k.region profile p).base + BitVec.ofNat 64 d, w, ops⟩ :=
  ⟨⟨_, k.member profile p, inside_offset (g.codeValid _ (k.member profile p)) fit pos⟩, ok⟩

theorem Scoped.cons {e : Event} {es : List Event} (head : inScope profile p e)
    (tail : Scoped profile p es) : Scoped profile p (e :: es) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | member
  · exact head
  · exact tail _ member

theorem Scoped.empty : Scoped profile p [] := by simp [Scoped]

end Quic.StreamNew.Registered
