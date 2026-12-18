import Proofs.QuicOnStreamFrameRetain

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.PeerStream.Registered (Agree)
open Quic.RxLimits (address)

variable {p : Profile} {b : Buffers} {m mem : Bytes} {v : Address}


theorem requestCell (g : Geometry p b) (d : Nat) (ok : d+8 ≤ 48) (align : d % 8 = 0) :
    LimitCell b.input (b.request + BitVec.ofNat 64 d) :=
  limitCell g.event (v := b.request) (n := 48) ⟨Nat.le_refl _,Nat.le_refl _⟩ g.requestAlign d ok align

theorem View.input (h : View b mem m) : InputSame b mem m :=
  fun v hv => h v (.inl hv)

variable (r : Resources b m)

def first := BitVec.ofNat 64 r.size.offset
def count := BitVec.ofNat 64 r.size.count
def stop := BitVec.ofNat 64 r.size.stop

theorem firstNat : (first r).toNat = r.size.offset := by
  rw [first,← r.offset,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (DropSpaceRecords.readBound _ _)

theorem countNat : (count r).toNat = r.size.count := by
  rw [count,← r.count,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (DropSpaceRecords.readBound _ _)

theorem stopEq : first r + count r = stop r := (BitVec.ofNat_add _ _).symm

theorem wrap : ((stop r).toNat < (first r).toNat) ↔ 2^64 ≤ r.size.stop := by
  have a := (first r).isLt
  have d := (count r).isLt
  rw [← stopEq,BitVec.toNat_add,firstNat,countNat,Span.stop]
  rw [firstNat] at a
  rw [countNat] at d
  omega

theorem high (small : r.size.stop < 2^64) :
    ((stop r >>> 62) = 0#64) ↔ r.size.stop < StreamRead.streamLimit := by
  simp only [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    stop,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,StreamRead.streamLimit]
  omega

theorem firstRead (h : View b mem m) (g : Geometry p b) :
    wordAt mem (b.request+16) = first r := by
  have a := h.input.read g 16 (by decide)
  rw [r.offset] at a
  exact a

theorem countRead (h : View b mem m) (g : Geometry p b) :
    wordAt mem (b.request+24) = count r := by
  have a := h.input.read g 24 (by decide)
  rw [r.count] at a
  exact a

end Quic.OnStreamFrame.Registered
