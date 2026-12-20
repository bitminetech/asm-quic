import Proofs.QuicStreamOutBorrow
import Proofs.QuicStreamOutControlView
import Expected.QuicStreamFrameData

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem)
open Quic.StreamRead (address metadata)

def ArenaStable (b : Buffers) (orig m : Bytes) :=
  ∀ i < b.q.arena, stable b i → m (address b.arena i).toNat = orig (address b.arena i).toNat

variable {p : Profile} {b : Buffers} {orig m : Bytes} {prior now : Word}
    {header payload : Nat → Prop} {k : StreamRead.Public}

theorem Geometry.stableArena (g : Geometry p b)
    (keep : ∀ v : Address, untouched p b v → m v.toNat = orig v.toNat) : ArenaStable b orig m := by
  intro i hi allowed
  have state : b.state.Contains (address b.arena i) :=
    offset_in g.state (includes (Nat.le_refl b.q.arena)) hi
  exact keep _ ⟨allowed,fun hit => g.recordState _ hit state,g.stateWire _ state,
    (List.pairwise_cons.mp g.apart).1 _ (by simp) _ state,
    fun hit => (List.pairwise_cons.mp g.apart).1 _ (by simp) _ state
      (submem (Geometry.scratchStack _ _) hit)⟩

theorem ArenaStable.word (h : ArenaStable b orig m) (g : Geometry p b)
    (old : Views prior orig) (current : Views now m) {d : Nat} (fit : d+8 ≤ b.q.arena)
    (safe : ∀ i < 8, stable b (d+i)) :
    now (address b.arena d) = prior (address b.arena d) := by
  have valid : (address b.arena d).toNat + 8 ≤ 2^64 :=
    subvalid g.state (inside_offset g.state (d := d) (w := 8) fit (by decide))
  rw [current _ valid,old _ valid]
  unfold wordAt
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro i hi
  have eq := h _ (by omega : d+i < b.q.arena) (safe i hi)
  have pos : (address b.arena d).toNat = b.arena.toNat+d := offset_nat g.state fit (by decide)
  have loc : (address b.arena (d+i)).toNat = b.arena.toNat+(d+i) :=
    offset_nat g.state (d := d+i) (w := 1) (by change _ ≤ b.q.arena;omega) (by decide)
  rw [loc,← Nat.add_assoc,← pos] at eq
  exact eq

theorem Loans.borrow (loans : Loans b prior header payload) (g : Geometry p b)
    (old : Views prior orig) (current : Views now m) (keep : ArenaStable b orig m)
    (queue : k.queue = b.q.queue) (base : k.arena = b.arena)
    (extent : k.values.arenaExtent = b.q.arena) :
    Borrow k prior now header payload := by
  refine ⟨loans.reader k queue base extent,?_⟩
  intro link live fit
  have bound : link+16 ≤ b.q.arena := extent ▸ fit.2.2
  have fixed := loans.headers link live
  unfold metadata
  rw [base,keep.word g old current (d := link) (by omega) (fun i hi => fixed i (by omega)),
    keep.word g old current (d := link+8) bound (fun i hi => by
      rw [Nat.add_assoc];exact fixed _ (by omega))]

theorem Loans.transfer (loans : Loans b prior header payload) (g : Geometry p b)
    (old : Views prior orig) (current : Views now m) (keep : ArenaStable b orig m)
    (child : StreamFrame.Registered.Buffers)
    (queue : child.q.queue = b.q.queue) (base : child.arena = b.arena)
    (extent : child.q.arena = b.q.arena) :
    StreamFrame.Registered.Loans p child now header payload ∧
    StreamFrame.Registered.outcome child now (byteView m) =
      StreamFrame.reference child.q (view b prior (byteView orig)).metadata
        (view b prior (byteView orig)).payload := by
  have agree (fit : StreamFrame.representable child.q) :=
    loans.borrow g old current keep (k := StreamFrame.Registered.readerKey p child fit) queue base extent
  refine ⟨fun fit _ => (agree fit).provenance,?_⟩
  have same (fit : StreamFrame.representable child.q) :
      let req := StreamFrame.readRequest child.q fit (StreamFrame.plan child.q fit)
      StreamRead.reference req child.q.queue (metadata now child.arena)
          (fun i => UInt8.ofBitVec (byteView m (address child.arena i))) =
        StreamRead.reference req child.q.queue (metadata prior b.arena)
          (fun i => UInt8.ofBitVec (byteView orig (address b.arena i))) := by
    intro req
    rw [← base]
    apply (agree fit).read
    intro i owned small
    change i < child.q.arena at small
    rw [extent] at small
    change m (address child.arena i).toNat = orig (address child.arena i).toNat
    rw [base];exact keep _ small (loans.payload _ owned)
  simp only [StreamFrame.Registered.outcome,view]
  unfold StreamFrame.reference
  split
  · rfl
  split
  next fit =>
    split
    · rfl
    split
    · rfl
    · simp only [same fit]
  · rfl

end Quic.StreamOut.Registered
