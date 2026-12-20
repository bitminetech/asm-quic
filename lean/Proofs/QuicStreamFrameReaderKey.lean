import Proofs.QuicStreamFramePayload

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid wordAt written)
open Quic.StreamRead (address)

def arenaWord (q : Request) := BitVec.ofNat 64 q.arena

def readerSlots (q : Request) (fit : representable q) :=
  [(80,q.offset.toBitVec),(88,lengthValue q fit),(96,arenaWord q),
   (104,payloadEnd q),(112,payloadStart q fit)]

variable {p : Profile} {b : Buffers} {m t u : Bytes} {fit : representable b.q}
    {slots xs : List (Nat × Address)} {l : Load p} {calls : Calls p}

theorem Installed.arenaWord_eq (bank : Installed p b m t slots) (g : Geometry p b)
    {prior : Word} (fields : Inputs b prior)
    (source : ∀ v : Address, v.toNat+8 ≤ 2^64 → prior v = wordView m v) :
    wordAt t b.arena = arenaWord b.q := by
  have bound : 0 + 8 ≤ b.q.arena := by have := g.conn;omega
  have same := bank.inArena g source (live := wordView t) (fun _ _ => rfl) bound
  simp [address] at same
  change wordView t b.arena = _
  rw [same,arenaWord,← fields.size,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Installed.offset_eq (bank : Installed p b m t slots) (g : Geometry p b)
    {prior : Word} (fields : Inputs b prior)
    (source : ∀ v : Address, v.toNat+8 ≤ 2^64 → prior v = wordView m v) :
    wordAt t b.request = b.q.offset.toBitVec := by
  have hit : inside b.args b.request 8 := by simpa using g.requestRead (d := 0) (by decide)
  exact (bank.requestWord g (after := wordAt t) source (fun _ _ => rfl) hit).trans fields.offset

theorem payloadEndNat (g : Geometry p b) :
    (payloadEnd b.q).toNat = b.q.start + b.q.room := by
  have := g.skip
  have := b.q.roomBound
  rw [payloadEnd,startWord,roomWord,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem payloadStartNat (g : Geometry p b) (h : representable b.q) :
    (payloadStart b.q h).toNat = b.q.start + overhead b.q h := by
  have := g.skip
  have := overheadBound b.q h
  rw [payloadStart,startWord,headerWord,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Setup.readerKey_eq (h : Setup p b fit m t slots xs)
    (used : ∀ x ∈ readerSlots b.q fit, x ∈ xs) (g : Geometry p b)
    {prior live : Word} (fields : Inputs b prior)
    (source : ∀ v : Address, v.toNat+8 ≤ 2^64 → prior v = wordView m v)
    (current : ∀ v : Address, v.toNat+8 ≤ 2^64 → live v = wordView t v)
    (linked : l.linkedEntry = (linkMap p).entry) (placed : Located l calls b)
    (bound : Resolved l calls) :
    StreamRead.keyOf (calls (readerSite p)) (childSP p b) b.stream b.arena
      (localPtr p b 80) (localPtr p b 96) b.output live = readerKey p b fit := by
  have get {i : Nat} {w : Address} (ok : i+8 ≤ 128) (mem : (i,w) ∈ readerSlots b.q fit) :
      live (localPtr p b i) = w :=
    (current _ (subvalid g.stack (g.localInside ok (by decide)))).trans (h.get (used _ mem))
  have stream (i : Nat) (ok : i+8 ≤ 352) :
      live (address b.stream i) = prior (address b.stream i) := by
    have hit : inside b.slot (address b.stream i) 8 := inside_offset g.slot ok (by decide)
    have valid : (address b.stream i).toNat+8 ≤ 2^64 := subvalid g.slot hit
    rw [current _ valid,source _ valid]
    exact sameWord g.slot hit (fun _ => h.bank.input g (by simp [Buffers.inputs]))
  have step (i j : Nat) : address (localPtr p b i) j = localPtr p b (i+j) := by
    rw [address,localPtr,localPtr,BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc]
  have count : (lengthValue b.q fit).toNat = (plan b.q fit).count := by
    have := (plan b.q fit).short
    rw [lengthValue,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have extent : (arenaWord b.q).toNat = b.q.arena := by
    unfold arenaWord
    rw [← fields.size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  obtain ⟨_,_,entry,ret⟩ := readerCoordinates linked placed bound
  rw [StreamRead.keyOf,entry,ret,step,step,step,
    get (i := 80) (w := b.q.offset.toBitVec) (by decide) (by simp [readerSlots]),
    get (i := 80+8) (w := lengthValue b.q fit) (by decide) (by simp [readerSlots]),
    get (i := 96+16) (w := payloadStart b.q fit) (by decide) (by simp [readerSlots]),
    get (i := 96+8) (w := payloadEnd b.q) (by decide) (by simp [readerSlots]),
    get (i := 96) (w := arenaWord b.q) (by decide) (by simp [readerSlots]),
    stream 72 (by decide),stream 88 (by decide),stream 96 (by decide),
    extent,count,payloadEndNat g,payloadStartNat g]
  change StreamRead.Public.mk _ _ _ _ _ _ _ _ _
    ⟨(prior (b.stream+72)).toNat,(prior (b.stream+88)).toNat,(prior (b.stream+96)).toNat⟩ = _
  rw [fields.head,fields.base,fields.written]
  rfl

theorem LengthPair.store (h : LengthPair p b fit t) (g : Geometry p b)
    {i : Nat} {w : Address} (bound : 56 ≤ i ∧ i+8 ≤ 128)
    (write : u = written t (localPtr p b i) w) : LengthPair p b fit u := by
  have eq (j : Nat) (hj : j < 2) :
      u (localPtr p b 48 + BitVec.ofNat 64 j).toNat =
      t (localPtr p b 48 + BitVec.ofNat 64 j).toNat := by
    have hit : (lengthArea p b).Contains (localPtr p b 48 + BitVec.ofNat 64 j) :=
      offset_in (lengthValid g) (includes (Nat.le_refl 8)) (by omega)
    have miss : ¬ ((localPtr p b i).toNat ≤ (localPtr p b 48 + BitVec.ofNat 64 j).toNat ∧
        (localPtr p b 48 + BitVec.ofNat 64 j).toNat < (localPtr p b i).toNat+8) := by
      simp only [Region.Contains,lengthArea,localNat g (d := 48) (n := 8) (by decide) (by decide)] at hit
      rw [localNat g bound.2 (by decide)]
      omega
    rw [write,written,Quic.HeapAlloc.Write.apply,if_neg miss]
  have lo := eq 0 (by decide)
  simp at lo
  erw [LengthPair,lo,eq 1 (by decide)]
  exact h

end Quic.StreamFrame.Registered
