import Proofs.QuicSegmentAddAfter
import Proofs.QuicSegmentAddChain

namespace Quic.SegmentAdd.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)

variable {p : Profile} {b : Buffers} {m n orig r : Bytes} {v u : Address} {d w : Nat} {x : Input}

structure Field (b : Buffers) (v : Address) (d : Nat) : Prop where
  span : d + 8 ≤ b.extent
  hit : inside b.arena v 8
  aligned : v.toNat % 8 = 0
  pos : v.toNat = b.state.toNat + d

theorem Geometry.field (g : Geometry p b) (eq : v = b.state + BitVec.ofNat 64 d)
    (span : d + 8 ≤ b.extent) (al : d % 8 = 0) : Field b v d := by
  subst v
  have pos : (b.state + BitVec.ofNat 64 d).toNat = b.state.toNat + d :=
    offset_nat g.state span (by decide)
  exact ⟨span,inside_offset g.state span (by decide),by have := g.stateAlign; omega,pos⟩

theorem Field.fit (f : Field b v d) (g : Geometry p b) : v.toNat + 8 ≤ 2^64 :=
  subvalid g.state f.hit

def StackSame (p : Profile) (b : Buffers) (m n : Bytes) :=
  ∀ u, inside (b.stack p) u 8 → wordAt n u = wordAt m u

theorem StackSame.trans {l : Bytes} (a : StackSame p b m n) (c : StackSame p b n l) :
    StackSame p b m l := fun u hit => (c u hit).trans (a u hit)

theorem stack_same (g : Geometry p b)
    (h : ∀ v : Address, (b.stack p).Contains v → n v.toNat = m v.toNat) :
    StackSame p b m n := by
  intro u cell
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have fit : (Region.mk u 8).Valid := subvalid g.stack cell
  have pos : (u + BitVec.ofNat 64 i).toNat = u.toNat + i :=
    offset_nat fit (w := 1) hi (by decide)
  rw [← pos]
  exact h _ (offset_in g.stack cell hi)

theorem Field.store (f : Field b v d) (g : Geometry p b)
    (h : Mirror b.extent (view m b.state) r) (small : w < 2^64)
    (mem : n = written m v (BitVec.ofNat 64 w)) :
    Mirror b.extent (view n b.state) ((Write.mk d 8 w).apply r) ∧ StackSame p b m n := by
  rw [mem,written,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  have same (u : Address) (away : ¬ b.arena.Contains u) :
      (Write.mk v.toNat 8 w).apply m u.toNat = m u.toNat :=
    if_neg (fun bad => away (submem f.hit bad))
  refine ⟨?_,stack_same g (fun u hit =>
    same _ (fun bad => g.stateApart (by simp) u bad hit))⟩
  · intro i hi
    rw [f.pos]
    change (Write.mk (b.state.toNat+d) 8 w).apply m (b.state.toNat+i) = _
    simp only [Write.apply, Nat.add_le_add_iff_left, Nat.add_assoc, Nat.add_lt_add_iff_left,
      Nat.add_sub_add_left]
    split
    · rfl
    · exact h i hi


def recordPtr (b : Buffers) (node : Nat) := b.state + BitVec.ofNat 64 node

structure Space (b : Buffers) (q : Request) (g : Gap) (node : Nat) : Prop where
  low : q.start ≤ g.start
  next : g.start < g.stop
  high : g.stop ≤ q.stop
  stop : q.stop < StreamRead.streamLimit
  input : q.source g.start + g.length ≤ b.dataSize
  room : node + 24 + g.length ≤ b.extent
  successor : g.successor < 2^64
  addr : node < 2^64
  link : Field b (recordPtr b g.link) g.link
  head : Field b (recordPtr b node) node
  offset : Field b (recordPtr b node + 8) (node+8)
  count : Field b (recordPtr b node + 16) (node+16)

variable {g : Gap} {node : Nat} {ns : List Nat} {q : Request}

theorem Agrees.space (a : Agrees b orig x) (geo : Geometry p b)
    (c : Cursor x m g.start g.link ns) (pend : Pending x ns g)
    (success : g.freshNode m ≠ 0) : Space b x.request g (g.freshNode m) := by
  obtain ⟨v⟩ := a.valid
  obtain ⟨_,_,_,pick⟩ := c.selected success
  have fit := (allocated_live pick).bounds
  change _ ∧ g.freshNode m + g.requested ≤ x.size ∧ g.freshNode m % 8 = 0 at fit
  have bound := a.fits geo
  have ext := a.extent
  have size := a.size
  have data := v.data
  have lo := c.lo
  have hi := pend.stop
  have lt := pend.nonempty
  unfold Request.count at data
  unfold Gap.requested at fit
  refine ⟨lo,lt,hi,v.limit,?_,by omega,?_,by omega,?_,?_,?_,?_⟩
  · unfold Request.source Gap.length;omega
  · rw [pend.successor];exact c.firstFits bound
  · exact geo.field rfl (by rw [ext];exact c.slot.bounds.1) c.slot.bounds.2
  · exact geo.field rfl (by omega) fit.2.2
  · exact geo.field (by rw [recordPtr,BitVec.ofNat_add,BitVec.add_assoc];rfl) (by omega) (by omega)
  · exact geo.field (by rw [recordPtr,BitVec.ofNat_add,BitVec.add_assoc];rfl) (by omega) (by omega)

theorem Space.startFits (h : Space b q g node) : g.start < 2^64 := by
  have := h.stop
  have := h.next
  have := h.high
  unfold StreamRead.streamLimit at *
  omega

theorem Space.lengthFits (h : Space b q g node) : g.length < 2^64 := by
  have := h.stop
  have := h.high
  unfold StreamRead.streamLimit at *
  unfold Gap.length
  omega

end Quic.SegmentAdd.Registered
