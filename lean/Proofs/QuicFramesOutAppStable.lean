import Proofs.QuicFramesOutPayloadData
import Proofs.QuicFramesOutGateWords
import Proofs.QuicFramesOutAppPermissions

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

variable {r : Address} {targets : ApplicationTargets}


open Quic.StreamRead (metadata)
open Quic.AppFrames (Stream)
variable {header payload : Nat → Prop} {prior now : Word} {k : StreamRead.Public} {job : Stream}

def ArenaStable (b : Buffers) (orig t : Bytes) :=
  ∀ i < b.q.arena, stable b i → t (address b.arena i).toNat = orig (address b.arena i).toNat

theorem DataView.appStable (h : DataView p b orig m q) (g : Geometry p b)
    (bank : Installed p b m t slots) : ArenaStable b orig t :=
  fun i hi clean => h.stableArena g bank (regionByte g.state hi) clean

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
    (hx : Slot.assigned job.source job.flags job.losses ∈ b.slots) (queue : k.queue = job.source.queue) (base : k.arena = b.arena)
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

theorem Loans.appTransfer (loans : Loans b prior header payload) (g : Geometry p b)
    (old : Views prior orig) (current : Views now t) (keep : ArenaStable b orig t) :
    AppFrames.Registered.Loans (appBuf p b q r targets) now header payload := by
  refine ⟨?_,?_,?_⟩
  · intro src f ls hx key queue base extent
    let job : Stream := ⟨src,view b prior (byteView orig),f,ls⟩
    exact (loans.borrow (job := job) g old current keep hx
      (k := key) queue base extent).provenance
  · intro link live i hi z mem
    exact loans.headers link live i hi z (applicationChanges b q ⟨p,r,targets⟩ mem)
  · intro i live z mem
    exact loans.payload i live z (applicationChanges b q ⟨p,r,targets⟩ mem)

theorem Loans.frames (loans : Loans b prior header payload) (g : Geometry p b)
    (old : Views prior orig) (current : Views now m) (keep : ArenaStable b orig m)
    (hx : Slot.assigned job.source job.flags job.losses ∈ b.slots) (s : AppFrames.State) (req : AppFrames.Request) (arena : req.arena = b.q.arena) :
    StreamOut.FrameAgreement (AppFrames.source req s job) (view b now (byteView m)) (view b prior (byteView orig)) := by
  intro r queue extent
  have size : r.arena = b.q.arena := extent.trans arena
  have same (fit : StreamFrame.representable r) :
      let req := StreamFrame.readRequest r fit (StreamFrame.plan r fit)
      StreamRead.reference req r.queue (metadata now b.arena)
          (fun i => UInt8.ofBitVec (byteView m (address b.arena i))) =
        StreamRead.reference req r.queue (metadata prior b.arena)
          (fun i => UInt8.ofBitVec (byteView orig (address b.arena i))) := by
    intro req
    let k : StreamRead.Public :=
      ⟨0,0,0,b.stream job.source.slot,b.arena,0,0,b.output,req,r.queue⟩
    apply (loans.borrow g old current keep hx (k := k) queue rfl size).read
    intro i owned small
    change i < r.arena at small
    rw [size] at small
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

end Quic.FramesOut.Registered
