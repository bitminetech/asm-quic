import Expected.QuicStreamFrameAddCall
import Proofs.QuicStreamFrameMixed

namespace Quic.StreamFrame.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (wordAt subvalid submem written wordPreserved)
open Quic.StreamRead (address)

variable {p : Profile} {b : Buffers} {fit : representable b.q} {m s t : Bytes}
    {saved : List (Nat × Address)} {v w : Address}

theorem recordLocation (b : Buffers) :
    b.packet + (b.q.gate.referenceCount.toBitVec <<< 4) + 64 = recordSlot b := by
  unfold recordSlot address slotIndex AddRef.slotOffset AddRef.refsOffset AddRef.refSize
  rw [BitVec.add_assoc,BitVec.add_comm _ (64 : Address)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,Nat.mul_comm]

theorem slotBound (gate : admitted b.q = true) : slotIndex b + 16 ≤ 160 := by
  have h : b.q.gate.referenceCount.toNat < 6 := admitted_slot gate
  unfold slotIndex AddRef.slotOffset AddRef.refsOffset AddRef.refSize
  omega

theorem recordHigh (b : Buffers) :
    recordSlot b + 8 = address b.packet (slotIndex b+8) := address_add _ _ _

theorem Geometry.slotLow (g : Geometry p b) (gate : admitted b.q = true) :
    inside b.record (recordSlot b) 8 :=
  inside_offset g.record (d := slotIndex b) (w := 8)
    (by change slotIndex b + 8 ≤ 160;have := slotBound gate;omega) (by decide)

theorem Geometry.slotHigh (g : Geometry p b) (gate : admitted b.q = true) :
    inside b.record (recordSlot b+8) 8 := by
  rw [recordHigh]
  exact inside_offset g.record (d := slotIndex b+8) (w := 8) (slotBound gate) (by decide)

theorem Geometry.slotAlign (g : Geometry p b) (gate : admitted b.q = true) :
    (recordSlot b).toNat % 8 = 0 ∧ (recordSlot b+8).toNat % 8 = 0 := by
  have n : (recordSlot b).toNat = b.packet.toNat + slotIndex b :=
    offset_nat g.record (d := slotIndex b) (w := 16) (slotBound gate) (by decide)
  have hi : (recordSlot b+8).toNat = b.packet.toNat + (slotIndex b+8) := by
    rw [recordHigh]
    exact offset_nat g.record (d := slotIndex b+8) (w := 8) (slotBound gate) (by decide)
  have := g.aligned b.packet (by simp)
  rw [n,hi]
  unfold slotIndex AddRef.slotOffset AddRef.refsOffset AddRef.refSize
  omega

theorem Geometry.notWritten (g : Geometry p b) (gate : admitted b.q = true)
    (away : ¬ b.record.Contains v) :
    (∀ i < 8, v ≠ recordSlot b + BitVec.ofNat 64 i) ∧
    (∀ i < 8, v ≠ recordSlot b + 8 + BitVec.ofNat 64 i) ∧
    (∀ i < 8, v ≠ b.packet + 48 + BitVec.ofNat 64 i) :=
  ⟨fun _ hi eq => away (eq.symm ▸ offset_in g.record (g.slotLow gate) hi),
   fun _ hi eq => away (eq.symm ▸ offset_in g.record (g.slotHigh gate) hi),
   fun _ hi eq => away (eq.symm ▸ offset_in g.record g.usedRange hi)⟩

theorem Geometry.inputArea (g : Geometry p b) :
    inside (b.scratch p) (localPtr p b 64) AddRef.refSize :=
  g.localScratch (by decide) (by decide)

theorem Retained.packet (h : Retained p b fit s saved) (g : Geometry p b)
    (frame : RecordOnly b s t) : Retained p b fit t saved := by
  apply h.preserve g
  intro i hi _
  apply sameWord g.scratch (g.frameWord hi (by decide))
  exact fun v live => frame v (fun hit => g.recordStack v hit live)

theorem Retained.below (h : Retained p b fit s saved) (g : Geometry p b)
    (low : v.toNat+8 ≤ (b.fp p).toNat) (store : t = written s v w) :
    Retained p b fit t saved := by
  apply h.preserve g
  intro i hi _
  have loc : (cell p b i).toNat = (b.fp p).toNat+i := offset_nat g.frameValid hi (by decide)
  rw [store,wordPreserved _ _ _ _ (by omega)]

theorem RefPair.below (h : RefPair p b fit s) (g : Geometry p b)
    (low : v.toNat+8 ≤ (b.fp p).toNat) (store : t = written s v w) :
    RefPair p b fit t := by
  subst t
  constructor
  · rw [wordPreserved _ _ _ _ (by rw [localNat g (n := 8) (by decide) (by decide)];omega)]
    exact h.header
  · rw [wordPreserved _ _ _ _ (by rw [localNat g (n := 8) (by decide) (by decide)];omega)]
    exact h.packed

theorem belowWrite (hit : inside (b.scratch p) v 8) (store : t = written s v w) :
    ∀ u : Address, ¬ (b.scratch p).Contains u → t u.toNat = s u.toNat := by
  intro u away
  have wr : Stored s t v 8 w.toNat := Stored.ofWrite store w.isLt
  apply wr.kept
  unfold inside at hit
  unfold Region.Contains at away
  omega

theorem Staging.below (h : Staging p b fit m s saved) (g : Geometry p b)
    (hit : inside (b.scratch p) v 8) (low : v.toNat+8 ≤ (b.fp p).toNat)
    (store : t = written s v w) : Staging p b fit m t saved :=
  ⟨h.ready.preserve g (belowWrite hit store),h.keep.below g low store⟩

end Quic.StreamFrame.Registered
