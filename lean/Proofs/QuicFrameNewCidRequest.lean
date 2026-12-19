import Proofs.QuicFrameNewCidSaving
import Proofs.QuicFrameNewCidSnapshot

namespace Quic.FrameNewCid.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
abbrev address (v : Address) (d : Nat) := v + BitVec.ofNat 64 d

variable {p : Profile} {b : Buffers} {m mem : Bytes} {v : Address}

structure LimitCell (r : Region) (v : Address) : Prop where
  hit : inside r v 8
  fit : v.toNat + 8 ≤ 2^64
  align : v.toNat % 8 = 0

theorem limitCell {r : Region} {n : Nat} (valid : r.Valid) (fit : inside r v n)
    (align : v.toNat % 8 = 0) (d : Nat) (bound : d + 8 ≤ n) (multiple : d % 8 = 0) :
    LimitCell r (address v d) := by
  have first := subvalid valid fit
  have hit := subinside fit (inside_offset first (d := d) (w := 8) bound (by decide))
  refine ⟨hit,subvalid valid hit,?_⟩
  have pos : (address v d).toNat = v.toNat + d :=
    offset_nat first (d := d) (w := 8) bound (by decide)
  rw [pos]
  omega

open Quic.StreamDropRx (readLE_agree)

theorem requestCell (g : Geometry p b) (d : Nat) (ok : d+8 ≤ 32) (align : d % 8 = 0) :
    LimitCell b.input (b.request + BitVec.ofNat 64 d) :=
  limitCell g.event (v := b.request) (n := 32) ⟨Nat.le_refl _,Nat.le_refl _⟩ g.requestAlign d ok align

def InputSame (b : Buffers) (mem m : Bytes) :=
  ∀ v : Address, b.input.Contains v → mem v.toNat = m v.toNat

theorem InputSame.read (h : InputSame b mem m) (g : Geometry p b) (d : Nat) (hd : d + 8 ≤ 32) :
    wordAt mem (b.request + BitVec.ofNat 64 d) = BitVec.ofNat 64 (readLE m (b.request.toNat+d) 8) := by
  have fit : b.request.toNat + 32 ≤ 2^64 := g.event
  unfold wordAt
  have pos : (b.request + BitVec.ofNat 64 d).toNat = b.request.toNat + d :=
    offset_nat (d := d) (w := 8) g.event hd (by decide)
  rw [pos]
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro i hi
  let x := BitVec.ofNat 64 (b.request.toNat + d + i)
  have eq : x.toNat = b.request.toNat + d + i := by
    simp only [x, BitVec.toNat_ofNat]; omega
  have hit : b.input.Contains x := by
    simp only [Buffers.input, Region.Contains, eq]; omega
  rw [← eq]
  exact h x hit

theorem View.input (h : View b mem m) : InputSame b mem m :=
  fun v hv => h v (.inl hv)

variable (r : Resources b m)

theorem View.connWord (h : View b mem m) (g : Geometry p b) :
    wordAt mem (b.request+0) = BitVec.ofNat 64 r.q.conn := by
  have a := h.input.read g 0 (by decide)
  rw [Nat.add_zero,r.connection] at a
  exact a

theorem View.firstWord (h : View b mem m) (g : Geometry p b) :
    wordAt mem (b.request+8) = BitVec.ofNat 64 r.q.first := by
  have a := h.input.read g 8 (by decide)
  rw [r.first] at a
  exact a

theorem View.stopWord (h : View b mem m) (g : Geometry p b) :
    wordAt mem (b.request+16) = BitVec.ofNat 64 r.q.stop := by
  have a := h.input.read g 16 (by decide)
  rw [r.stop] at a
  exact a

theorem View.kindWord (h : View b mem m) (g : Geometry p b) :
    wordAt mem (b.request+24) = BitVec.ofNat 64 r.q.kind := by
  have a := h.input.read g 24 (by decide)
  rw [r.kind] at a
  exact a

theorem Geometry.args_fit (g : Geometry p b) (d : Nat) (hd : d+8 ≤ 48) (align : d % 8 = 0) :
    Cell p b (b.staged p + BitVec.ofNat 64 d) := by
  unfold Buffers.staged
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply g.cell rfl <;> cases p <;> simp only [frame,writable] <;> omega

theorem Geometry.args_pos (g : Geometry p b) (d : Nat) (hd : d+8 ≤ 48) :
    (b.staged p + BitVec.ofNat 64 d).toNat = (b.staged p).toNat + d := by
  have valid : (Region.mk (b.staged p) 48).Valid := by
    have hh : inside (b.scratch p) (b.staged p) 48 :=
      g.frameWord (by cases p <;> decide) (by decide)
    exact subvalid g.scratch hh
  exact offset_nat (d := d) (w := 8) valid hd (by decide)

theorem View.packet (h : View b mem m) (v : Address) (hv : b.source.Contains v) :
    cpuRead mem v = cpuRead m v := by
  exact congrArg UInt8.toBitVec (h v (.inr (.inr (.inr hv))))

end Quic.FrameNewCid.Registered
