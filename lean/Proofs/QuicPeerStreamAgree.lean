import Proofs.QuicPeerStreamOrdinal

namespace Quic.PeerStream.Registered

open Quic.HeapAlloc Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in)

def Agree (n : Nat) (x y : Bytes) := ∀ i < n, x i = y i

variable {x y z m mem : Bytes} {n k w i j : Nat} {l : Layout} {xs : List Nat}
    {b : Buffers} {p : Profile}

theorem Agree.refl (n : Nat) (m : Bytes) : Agree n m m := fun _ _ => rfl

theorem Agree.trans (a : Agree n x y) (b : Agree n y z) : Agree n x z :=
  fun _ hi => (a _ hi).trans (b _ hi)

theorem Agree.read (same : Agree n x y) (fit : k+w ≤ n) :
    readLE x k w = readLE y k w :=
  Quic.StreamDropRx.readLE_agree fun _ hi => same _ (by omega)

theorem Agree.write (same : Agree n x y) (op : Write) : Agree n (op.apply x) (op.apply y) := by
  intro i hi
  simp only [Write.apply,same i hi]

theorem Agree.fold (same : Agree n x y) (ops : List Write) :
    Agree n (ops.foldl (fun a v => v.apply a) x) (ops.foldl (fun a v => v.apply a) y) := by
  induction ops generalizing x y with
  | nil => exact same
  | cons op rest ih => exact ih (same.write op)

theorem View.agree (h : View b mem m) (g : Geometry p b) :
    Agree b.extent (view mem b.state) (view m b.state) := by
  intro i hi
  have fit : b.state.toNat + b.extent ≤ 2^64 := g.state
  let v := BitVec.ofNat 64 (b.state.toNat + i)
  have eq : v.toNat = b.state.toNat + i := by simp only [v,BitVec.toNat_ofNat]; omega
  have hit : b.arena.Contains v := by simp only [Buffers.arena,Region.Contains,eq]; omega
  unfold view
  rw [← eq]
  exact h v (.inr hit)

theorem Agree.links (same : Agree n x y) (bounds : StreamFree.Bounds l.base n)
    (links : StreamFree.Links l.base y k xs) (room : k+8 ≤ n) :
    StreamFree.Links l.base x k xs := by
  induction links with
  | nil endLink => exact .nil ((same.read room).trans endLink)
  | @cons k i tail ptr ok live owner rest ih =>
    have fit := bounds.slot_fit ok
    apply StreamFree.Links.cons ((same.read room).trans ptr) ok
    · exact (same.read (by omega)).trans live
    · exact (same.read (by omega)).trans owner
    · apply ih; unfold StreamFree.Layout.next; omega

theorem Agree.directory (same : Agree n x y) (d : Directory l n y xs) :
    Directory l n x xs := by
  have low := d.bounds.root_fit
  have high := d.bounds.extent
  unfold fixedBytes StreamFree.Layout.root at low
  refine ⟨d.bounds,?_,d.distinct,same.links d.bounds d.chain (by unfold StreamFree.Layout.root; omega)⟩
  constructor
  · exact (same.read (by unfold ConnAt.metadataOffset; omega)).trans d.header.connTable
  · exact (same.read (by omega)).trans d.header.connCount
  · exact (same.read (by unfold StreamAt.metadataOffset; omega)).trans d.header.streamTable
  · exact (same.read (by omega)).trans d.header.streamCount
  · exact (same.read (by omega)).trans d.header.live

theorem Agree.choice (same : Agree n x y) (bounds : StreamFree.Bounds l.base n) :
    StreamNew.selected l x = StreamNew.selected l y := by
  apply StreamNew.public_selection
  intro i hi
  have fit := bounds.slot_fit hi
  rw [same.read (k := l.base.slot i + 4) (w := 4) (by omega)]

theorem Agree.reserve (same : Agree n x y) (bounds : StreamFree.Bounds l.base n)
    (ok : i < l.count) :
    Agree n (StreamNew.reserve l x i) (StreamNew.reserve l y i) := by
  have fit := bounds.slot_fit ok
  have read := same.read (k := l.base.slot i) (w := 4) (by omega)
  intro j hj
  simp only [StreamNew.reserve,read,same j hj]

theorem Agree.fields (same : Agree n x y) (bounds : StreamFree.Bounds l.base n)
    (r : StreamNew.Request) (i : Nat) : StreamNew.fields l x r i = StreamNew.fields l y r i := by
  have low := bounds.root_fit
  have high := bounds.extent
  have root := same.read (k := l.base.root) (w := 8) (by omega)
  unfold fixedBytes StreamFree.Layout.root at low
  have credit := same.read (k := l.base.conn + (if r.pending then 2072 else 2064)) (w := 8)
    (by split <;> omega)
  unfold StreamNew.fields StreamNew.credit
  rw [same.read (k := l.base.conn) (w := 4) (by omega),root,credit,same.read (k := 128) (w := 8) (by omega)]

theorem Agree.result (same : Agree n x y) (bounds : StreamFree.Bounds l.base n)
    {r s : Bytes} (eq : StreamNew.decode r = StreamNew.decode s) :
    Agree n (StreamNew.result l x r) (StreamNew.result l y s) := by
  unfold StreamNew.result
  rw [same.choice bounds]
  cases pick : StreamNew.selected l y with
  | none => exact same
  | some off =>
    obtain ⟨i,rfl,ok,_⟩ := StreamNew.first pick
    simp only [Nat.mul_div_cancel _ (show 0 < StreamAt.stride by decide),StreamNew.install,eq,
      same.fields bounds]
    exact (same.reserve bounds ok).fold _

end Quic.PeerStream.Registered
