import Proofs.QuicPeerStreamVacancies

namespace Quic.PeerStream.Registered

open Quic.HeapAlloc
variable {x y : Bytes} {l : Layout} {n k i bit : Nat} {xs ys : List Nat}

theorem links_unique (bounds : StreamFree.Bounds l.base n)
    (d : StreamFree.Links l.base x k xs) (d' : StreamFree.Links l.base x k ys) : xs = ys := by
  have limit := bounds.streamBound
  induction d generalizing ys with
  | nil stop =>
    cases d' with
    | nil => rfl
    | cons ptr fit _ _ _ => unfold noBlock at stop; omega
  | cons ptr fit _ _ _ ih =>
    cases d' with
    | nil stop => unfold noBlock at stop; omega
    | cons next _ _ _ tail =>
      cases ptr.symm.trans next
      exact congrArg (List.cons _) (ih tail)

theorem layout_unique {r : Layout} (d : Directory l n x xs) (d' : Directory r n y ys)
    (same : Agree n x y) (conn : l.base.conn = r.base.conn) : l = r := by
  have low := d.bounds.root_fit
  have high := d.bounds.extent
  unfold fixedBytes at low
  have c : l.connections = r.connections :=
    d.header.connCount.symm.trans ((same.read (by omega)).trans d'.header.connCount)
  have s : l.count = r.count :=
    d.header.streamCount.symm.trans ((same.read (by omega)).trans d'.header.streamCount)
  have o : l.owner = r.owner := by
    simp only [StreamFree.Layout.conn,ConnAt.slotOffset,ConnAt.stride,StreamNew.Layout.base] at conn
    omega
  cases l
  cases r
  congr

structure SameOutcome (n : Nat) (a b : Outcome) : Prop where
  error : a.error = b.error
  offset : a.offset = b.offset
  arena : Agree n a.arena b.arena

theorem Agree.added (same : Agree n x y) (bounds : StreamFree.Bounds l.base n)
    (ok : i < l.count) :
    Agree n (add l x bit k i) (add l y bit k i) := by
  unfold add
  rw [same.fields bounds]
  exact ((same.reserve bounds ok).fold _).write _

theorem Agree.opened (same : Agree n x y) (bounds : StreamFree.Bounds l.base n) (later : Nat) :
    SameOutcome n (openThrough l bit x k later) (openThrough l bit y k later) := by
  induction later generalizing x y k with
  | zero =>
    rw [openThrough,openThrough,same.choice bounds]
    cases pick : StreamNew.selected l y with
    | none => exact ⟨rfl,rfl,same⟩
    | some off =>
      obtain ⟨i,rfl,ok,_⟩ := StreamNew.first pick
      simp only [Nat.mul_div_cancel _ (show 0 < StreamAt.stride by decide)]
      exact ⟨rfl,rfl,same.added bounds ok⟩
  | succ later ih =>
    rw [openThrough,openThrough,same.choice bounds]
    cases pick : StreamNew.selected l y with
    | none => exact ⟨rfl,rfl,same⟩
    | some off =>
      obtain ⟨i,rfl,ok,_⟩ := StreamNew.first pick
      simp only [Nat.mul_div_cancel _ (show 0 < StreamAt.stride by decide)]
      exact ih (same.added bounds ok)

theorem Agree.reference (same : Agree n x y) (d : Directory l n x xs)
    (id : EthLib.Networking.Quic.Varint) :
    SameOutcome n (PeerStream.reference l x xs id) (PeerStream.reference l y xs id) := by
  have matchedSlots : slots l x xs = slots l y xs := by
    apply List.map_congr_left
    intro i hi
    have fit := d.bounds.slot_fit (d.chain.valid hi)
    rw [same.read (k := l.base.slot i + 32) (w := 8) (by omega)]
  unfold PeerStream.reference
  rw [matchedSlots]
  split
  · exact ⟨rfl,rfl,same⟩
  cases StreamFind.first (BitVec.ofNat 64 id.val) (slots l y xs) with
  | some => exact ⟨rfl,rfl,same⟩
  | none =>
    have low := d.bounds.root_fit
    have high := d.bounds.extent
    unfold StreamFree.Layout.root at low
    have field (j) (hj : j ≤ 2184) := same.read (k := l.base.conn+j) (w := 8) (by omega)
    simp only [missing,field 16 (by decide),field 2152 (by decide),
      field 2168 (by decide),field 2160 (by decide)]
    split
    · exact ⟨rfl,rfl,same⟩
    split
    · exact ⟨rfl,rfl,same⟩
    split
    · exact ⟨rfl,rfl,same⟩
    exact same.opened d.bounds _

theorem sameReference {b d : Buffers} (a : Resources b x) (r : Resources d y)
    (ext : b.extent = d.extent) (arena : Agree b.extent (view x b.state) (view y d.state))
    (req : Agree 16 (view x b.request) (view y d.request)) :
    SameOutcome b.extent (expected a) (expected r) := by
  have words (i) (hi : i+8 ≤ 16) :
      readLE x (b.request.toNat+i) 8 = readLE y (d.request.toNat+i) 8 := by
    apply StreamDropRx.readLE_agree
    intro j hj
    simpa only [view,Nat.add_assoc] using req (i+j) (by omega)
  have conn := words 0 (by decide)
  rw [Nat.add_zero,Nat.add_zero,a.owner,r.owner] at conn
  have q := words 8 (by decide)
  rw [a.query,r.query] at q
  have id : a.id = r.id := by cases ha : a.id; cases hr : r.id; rw [ha,hr] at q; congr
  have dir := r.input.directory
  rw [← ext] at dir
  have layout := layout_unique a.input.directory dir arena conn
  rw [← layout] at dir
  have list := links_unique a.input.bounds a.input.chain (arena.directory dir).chain
  unfold expected
  rw [← id,← layout,← list]
  exact arena.reference a.input.directory _

end Quic.PeerStream.Registered
