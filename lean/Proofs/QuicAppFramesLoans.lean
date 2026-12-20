import Proofs.QuicAppFramesWriterAccess
import Proofs.QuicAppFramesFixed
import Proofs.QuicStreamOutBorrow

namespace Quic.AppFrames.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem)
open Quic.StreamRead (address metadata)

def ArenaStable (b : Buffers) (orig m : Bytes) :=
  ∀ i < b.q.arena, stable b i → m (address b.arena i).toNat = orig (address b.arena i).toNat

variable {p : Profile} {b : Buffers} {orig m : Bytes} {prior now : Word}
    {header payload : Nat → Prop} {k : StreamRead.Public} {job : Stream} {s : State} {calls : Calls p} {layout : WriterMap p}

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
    (hx : StreamSlot job ∈ b.slots) (queue : k.queue = job.source.queue) (base : k.arena = b.arena)
    (extent : k.values.arenaExtent = b.q.arena) :
    StreamOut.Registered.Borrow k prior now header payload := by
  refine ⟨loans.reader _ _ _ hx k queue base extent,?_⟩
  intro link live fit
  have bound : link+16 ≤ b.q.arena := extent ▸ fit.2.2
  have fixed := loans.headers link live
  unfold metadata
  rw [base,keep.word g old current (d := link) (by omega) (fun i hi => fixed i (by omega)),
    keep.word g old current (d := link+8) bound (fun i hi => by
      rw [Nat.add_assoc];exact fixed _ (by omega))]

theorem Loans.transfer (loans : Loans b prior header payload) (g : Geometry p b)
    (old : Views prior orig) (current : Views now m) (keep : ArenaStable b orig m)
    (hx : StreamSlot job ∈ b.slots) :
    StreamOut.Registered.Loans (writer b calls layout s job) now header payload := by
  refine ⟨fun key queue base extent => (loans.borrow g old current keep hx
    (k := key) queue base extent).provenance,?_,?_⟩
  · intro link live i hi r mem
    exact loans.headers link live i hi r (writerChanges (calls := calls)
      (layout := layout) (s := s) hx mem)
  · intro i live r mem
    exact loans.payload i live r (writerChanges (calls := calls)
      (layout := layout) (s := s) hx mem)

theorem Loans.frames (loans : Loans b prior header payload) (g : Geometry p b)
    (old : Views prior orig) (current : Views now m) (keep : ArenaStable b orig m)
    (hx : StreamSlot job ∈ b.slots) (s : State) :
    StreamOut.FrameAgreement (source b.q s job) (view b now (byteView m)) (view b prior (byteView orig)) := by
  intro r queue extent
  have same (fit : StreamFrame.representable r) :
      let req := StreamFrame.readRequest r fit (StreamFrame.plan r fit)
      StreamRead.reference req r.queue (metadata now b.arena)
          (fun i => UInt8.ofBitVec (byteView m (address b.arena i))) =
        StreamRead.reference req r.queue (metadata prior b.arena)
          (fun i => UInt8.ofBitVec (byteView orig (address b.arena i))) := by
    intro req
    let k : StreamRead.Public :=
      ⟨0,0,0,b.stream job.source.slot,b.arena,0,0,b.output,req,r.queue⟩
    apply (loans.borrow g old current keep hx (k := k) queue rfl extent).read
    intro i owned small
    change i < r.arena at small
    rw [extent] at small
    change m (address b.arena i).toNat = orig (address b.arena i).toNat
    exact keep _ small (loans.payload _ owned)
  simp only [view]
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

theorem Loans.fixed (loans : Loans b prior header payload) (g : Geometry p b)
    (old : Views prior orig) (keep : ArenaStable b orig m)
    (hx : StreamSlot job ∈ b.slots) (packet : PacketView b m s.packet)
    (original : job.view = view b prior (byteView orig)) :
    StreamOut.Fixed (StreamOut.Registered.finalState (writer b calls layout s job) m)
      (runStream b.q s job) := by
  unfold runStream
  rw [original]
  exact StreamOut.fixed_reference (source b.q s job) job.flags job.losses s.gate
    (before := packetAt b (byteView m)) (after := s.packet) packet
    (loans.frames g old (now := wordAt m) (fun _ _ => rfl) keep hx s)

end Quic.AppFrames.Registered
