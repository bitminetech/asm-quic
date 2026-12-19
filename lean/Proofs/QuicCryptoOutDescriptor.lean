import Proofs.QuicCryptoOutSuffix
import Proofs.QuicCryptoOutSaving

namespace Quic.CryptoOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem subvalid written wordAt wordWritten wordPreserved)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers} {m src out : Bytes} {x : Input} {v : Address}

theorem Geometry.descriptorCells (g : Geometry p b) :
    Cell p b (b.descriptor p) ∧ Cell p b (b.descriptor p + 8) ∧
      (b.descriptor p + 8).toNat = (b.descriptor p).toNat + 8 := by
  let d := match p with
    | .linuxArm | .macosArm | .windowsArm => 96
    | .linuxRV => 112
    | _ => 0
  have ptr : b.descriptor p = b.fp p + BitVec.ofNat 64 d := by cases p <;> rfl
  have next : b.descriptor p + 8 = b.fp p + BitVec.ofNat 64 (d+8) := by
    rw [ptr,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have pair : (Region.mk (b.descriptor p) 16).Valid := subvalid g.scratch g.descriptor.1
  exact ⟨g.cell ptr (by cases p <;> decide) (by cases p <;> decide),
    g.cell next (by cases p <;> decide) (by cases p <;> decide),
    offset_nat pair (d := 8) (w := 8) (by change 8+8 ≤ 16;decide) (by decide)⟩

theorem mirrorStack (geo : Geometry p b) (h : Mirror b.extent (view m b.state) src)
    (ok : inside (b.stack p) v 8) (w : Address) :
    Mirror b.extent (view (written m v w) b.state) src := by
  have orig : View b m m := fun _ _ => rfl
  have keep := (orig.stack geo ok w).region geo.state (.inr (.inl rfl))
  exact fun i hi => (keep i hi).trans (h i hi)

structure Descriptor (p : Profile) (b : Buffers) (x : Input) (m : Bytes) : Prop where
  good : x.Proceed
  arena : Mirror b.extent (view m b.state) x.prepared
  count : wordAt m (b.descriptor p) = BitVec.ofNat 64 x.request.count
  offset : wordAt m (b.descriptor p + 8) = 0

theorem describe (g : Geometry p b) (go : x.Proceed)
    (state : Mirror b.extent (view m b.state) x.prepared)
    (count : wordAt m (b.descriptor p) = BitVec.ofNat 64 x.request.count) :
    Descriptor p b x (written m (b.descriptor p + 8) 0) := by
  obtain ⟨_,hi,addr⟩ := g.descriptorCells
  exact ⟨go,mirrorStack g state hi.read 0,
    (wordPreserved _ _ _ _ (.inr (by omega))).trans count,wordWritten _ _ _⟩

theorem Descriptor.used (d : Descriptor p b x m) (g : Geometry p b)
    (a : Agrees b src x) (sz : x.size ≤ 2^64) :
    Word p b m (b.state + BitVec.ofNat 64 x.request.transcript) (BitVec.ofNat 64 x.used) := by
  obtain ⟨v⟩ := a.valid
  have span := (fields v.layout).2.2
  have ext := a.extent
  have w := arenaWord g d.arena (d := x.request.transcript) (by omega) v.layout.transcriptAligned
  rw [(Input.preparedFields v d.good sz).2.2] at w
  exact w

theorem Descriptor.stack (d : Descriptor p b x m) (g : Geometry p b)
    (ok : inside (b.stack p) v 8) (below : v.toNat + 8 ≤ (b.descriptor p).toNat) (w : Address) :
    Descriptor p b x (written m v w) := by
  have pos := g.descriptorCells.2.2
  exact ⟨d.good,mirrorStack g d.arena ok w,(wordPreserved _ _ _ _ (.inl below)).trans d.count,
    (wordPreserved _ _ _ _ (.inl (by omega))).trans d.offset⟩

end Quic.CryptoOut.Registered
