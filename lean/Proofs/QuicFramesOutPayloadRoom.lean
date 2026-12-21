import Expected.QuicFramesOutPayload
import Proofs.QuicFramesOutCryptoMin
import Proofs.QuicFramesOutServed
import Proofs.QuicFramesOutWire

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamFrame.Registered (Placed address_add)
open Quic.StreamRead (snapshot address)

variable {p : Profile} {b : Buffers} {q s : State} {n i : Nat}
    {orig m t u : Bytes} {slots : List (Nat × Address)}

def copyAligned (b : Buffers) (q : State) (n : Nat) :=
  (b.atByte n).toNat % 8 = 0 ∧ (sourceAt b q).toNat % 8 = 0

instance (b : Buffers) (q : State) (n : Nat) : Decidable (copyAligned b q n) := by
  unfold copyAligned;infer_instance

structure PayloadRoom (b : Buffers) (q : State) (n : Nat) : Prop where
  go : emitCrypto b q = true
  fit : b.start + n + sendCount b q ≤ 1184

theorem PayloadRoom.pos (r : PayloadRoom b q n) : 0 < sendCount b q := sendCountPos r.go

theorem PayloadRoom.range (r : PayloadRoom b q n) :
    q.sent.toNat + sendCount b q ≤ b.cryptoSize := by
  have := r.pos
  unfold sendCount at *
  omega

theorem sourceAddr (b : Buffers) (q : State) :
    sourceAt b q = address b.source q.sent.toNat := by
  simp only [sourceAt,address,UInt64.toNat,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem PayloadRoom.src (r : PayloadRoom b q n) (g : Geometry p b) :
    inside b.state (sourceAt b q) (sendCount b q) := by
  have := r.pos
  have := r.range
  have span := (g.extent (by omega)).2
  rw [sourceAddr]
  have full : inside b.state b.source b.cryptoSize :=
    inside_offset g.state span (by omega)
  exact subinside full (inside_offset (subvalid g.state full) r.range r.pos)

theorem PayloadRoom.dst (r : PayloadRoom b q n) (g : Geometry p b) :
    inside b.wire (b.atByte n) (sendCount b q) := by
  rw [byteAddr]
  exact inside_offset g.wire r.fit r.pos

theorem PayloadRoom.srcHit (r : PayloadRoom b q n) (g : Geometry p b) (hi : i < sendCount b q) :
    b.state.Contains (address (sourceAt b q) i) := offset_in g.state (r.src g) hi

theorem PayloadRoom.dstHit (r : PayloadRoom b q n) (g : Geometry p b) (hi : i < sendCount b q) :
    b.wire.Contains (address (b.atByte n) i) := offset_in g.wire (r.dst g) hi

theorem PayloadRoom.dstNat (r : PayloadRoom b q n) (g : Geometry p b) (hi : i < sendCount b q) :
    (address (b.atByte n) i).toNat = (b.atByte n).toNat + i :=
  offset_nat (subvalid g.wire (r.dst g)) (d := i) (w := 1) hi (by decide)

theorem PayloadRoom.srcNat (r : PayloadRoom b q n) (g : Geometry p b) (hi : i < sendCount b q) :
    (address (sourceAt b q) i).toNat = (sourceAt b q).toNat + i :=
  offset_nat (subvalid g.state (r.src g)) (d := i) (w := 1) hi (by decide)

theorem countArea (g : Geometry p b) : inside (b.stack p) (cell p b (countSlot p)) 8 :=
  subinside (Geometry.scratchStack p b) (g.frameWord (by cases p <;> decide) (by decide))

theorem countAligned (g : Geometry p b) : (cell p b (countSlot p)).toNat % 8 = 0 := by
  unfold cell
  rw [offset_nat g.frameValid (d := countSlot p) (w := 8) (by change _ ≤ frame p;cases p <;> decide) (by decide)]
  have := g.fp_aligned
  have h : countSlot p % 8 = 0 := by cases p <;> decide
  dsimp only
  omega

theorem PayloadRoom.grant (r : PayloadRoom b q n) (g : Geometry p b) (calls : Calls p)
    (ok : copyAligned b q n) (valid : (copyCode p b).Valid)
    (apart : b.wire.Disjoint (copyCode p b)) :
    Copy.Registered.EntryGeometry p (copyKey p b calls (b.atByte n) (sourceAt b q) (sendCount b q)) := by
  refine ⟨subvalid g.state (r.src g),subvalid g.wire (r.dst g),subvalid g.stack (countArea g),
    subvalid g.stack g.childStack,valid,ok.2,ok.1,countAligned g,?_,?_,?_,?_⟩
  · exact fun v hv hit => g.stateWire v (submem (r.src g) hit) (submem (r.dst g) hv)
  · exact fun v hv hit => g.wireStack v (submem (r.dst g) hv) (submem (countArea g) hit)
  · exact fun v hv hit => g.wireStack v (submem (r.dst g) hv) (submem g.childStack hit)
  · exact fun v hv hit => apart v (submem (r.dst g) hv) hit

end Quic.FramesOut.Registered
