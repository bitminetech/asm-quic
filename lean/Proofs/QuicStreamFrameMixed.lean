import Proofs.QuicStreamFrameStaging

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes readLE)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem written)
open Quic.StreamDropRx (readLE_bound)

theorem lowFour (m : Bytes) (v : Address) :
    (wordAt m v).setWidth 32 = BitVec.ofNat 32 (readLE m v.toNat 4) := by
  have full := readLE_bound m v.toNat 8
  have low := readLE_split m v.toNat 4 4
  change readLE m v.toNat 8 = _ at low
  apply BitVec.eq_of_toNat_eq
  simp only [wordAt,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt full]
  omega

theorem lowOne (m : Bytes) (v : Address) :
    (wordAt m v).setWidth 8 = (m v.toNat).toBitVec := by
  have full := readLE_bound m v.toNat 8
  have low := Quic.StreamDropRx.readLE_succ m v.toNat 7
  change readLE m v.toNat 8 = _ at low
  apply BitVec.eq_of_toNat_eq
  simp only [wordAt,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt full]
  change _ = (m v.toNat).toNat
  have := (m v.toNat).toBitVec.isLt
  change (m v.toNat).toNat < 256 at this
  omega

theorem refFlags (q : Request) (fit : representable q) :
    (finWord (plan q fit).fin).setWidth 8 = (refValue q fit).flags := by
  simp only [refValue,recovery,finWord]
  split <;> rfl

variable {p : Profile} {b : Buffers} {fit : representable b.q} {m s t : Bytes}
    {d n x : Nat}

theorem Geometry.localScratch (g : Geometry p b) (bound : d+n ≤ 128) (pos : 0 < n) :
    inside (b.scratch p) (localPtr p b d) n :=
  g.frameWord (off := bodyStart p+d) (by cases p <;> simp only [bodyStart,frame] <;> omega) pos

theorem Geometry.localValid (g : Geometry p b) (bound : d+n ≤ 128) (pos : 0 < n) :
    (localPtr p b d).toNat+n ≤ 2^64 := subvalid g.scratch (g.localScratch bound pos)

theorem Geometry.localWritable (g : Geometry p b) (bound : d+n ≤ 128) (pos : 0 < n)
    (i : Nat) (hi : i < n) : Writable p b (localPtr p b d + BitVec.ofNat 64 i) :=
  .inr (.inr (.inr (offset_in g.scratch (g.localScratch bound pos) hi)))

theorem Stored.scratch (g : Geometry p b) (store : Stored s t (localPtr p b d) n x)
    (bound : d+n ≤ 128) (pos : 0 < n) (v : Address) (away : ¬ Writable p b v) :
    t v.toNat = s v.toNat := by
  have hit := g.localScratch bound pos
  have miss : ¬ (b.scratch p).Contains v := fun h => away (.inr (.inr (.inr h)))
  apply store.kept
  unfold inside at hit
  unfold Region.Contains at miss
  omega

theorem localPlus (p : Profile) (b : Buffers) (d i : Nat) :
    localPtr p b d + BitVec.ofNat 64 i = localPtr p b (d+i) := by
  simp only [localPtr,BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc]

theorem composeRef {r u v : Bytes} (g : Geometry p b)
    (kind : Stored m r (localPtr p b 64) 1 2)
    (flags : Stored r u (localPtr p b 65) 1 (refValue b.q fit).flags.toNat)
    (gen : Stored u v (localPtr p b 66) 2 (b.q.generation.toBitVec.setWidth 16).toNat)
    (slot : Stored v s (localPtr p b 68) 4 b.q.slot.toBitVec.toNat)
    (tail : Stored s t (localPtr p b 72) 8 (refValue b.q fit).offsetLength.toNat) :
    RefPair p b fit t := by
  refine refPair (m := m) g ?_ tail
  refine storeHeader (r := u) (t := v) (refValue b.q fit) (g.localValid (by decide) (by decide)) kind ?_ ?_ ?_
  · rw [show localPtr p b 64 + 1 = localPtr p b (64+1) from localPlus p b 64 1];exact flags
  · rw [show localPtr p b 64 + 2 = localPtr p b (64+2) from localPlus p b 64 2];exact gen
  · rw [show localPtr p b 64 + 4 = localPtr p b (64+4) from localPlus p b 64 4];exact slot

end Quic.StreamFrame.Registered
