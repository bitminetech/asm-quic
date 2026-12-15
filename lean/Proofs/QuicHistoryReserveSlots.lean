import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

def Within (r s : Region) := inside s r.base r.size

theorem Within.valid (h : Within r q) (v : q.Valid) : r.Valid :=
  Nat.le_trans h.2 v

theorem Within.contains (h : Within r q) {x : Address} (hx : r.Contains x) :
    q.Contains x := ⟨Nat.le_trans h.1 hx.1,Nat.lt_of_lt_of_le hx.2 h.2⟩

theorem Within.left (h : Within r q) {u} (sep : q.Disjoint u) : r.Disjoint u :=
  fun _ x y => sep _ (h.contains x) y

theorem Within.right (h : Within r q) {u : Region} (sep : u.Disjoint q) : u.Disjoint r :=
  fun _ x y => sep _ x (h.contains y)

def argumentOffset : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 40
  | .linuxRV => 112
  | _ => 96

def slot (b : Buffers) (p : Profile) (i : Nat) := Offset (b.stack p).base i

def Data.allocBuffers (d : Data p) : HeapAlloc.Registered.Buffers :=
  ⟨d.b.allocator,d.b.state,slot d.b p (argumentOffset p),slot d.b p (argumentOffset p+8),
    (d.b.stack p).base, HeapAlloc.Registered.returnPC d.allocLoad,d.b.extent⟩

def Data.freeBuffers (d : Data p) : HeapFree.Registered.Buffers :=
  ⟨d.b.release,d.b.state,slot d.b p (argumentOffset p+16),
    (d.b.stack p).base,HeapFree.Registered.returnPC d.freeLoad,d.b.extent⟩

theorem stackNat (d : Data p) :
    (d.b.stack p).base.toNat = d.b.sp.toNat - frameSize p := by
  have h := d.valid.stack
  have small : frameSize p < 2^64 := by cases p <;> decide
  change (d.b.sp - BitVec.ofNat 64 (frameSize p)).toNat = _
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  rw [show 2^64 - frameSize p + d.b.sp.toNat = 2^64 + (d.b.sp.toNat - frameSize p) by omega]
  rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

theorem stackAlign (d : Data p) : (d.b.stack p).base.toNat % 16 = p.stack := by
  rw [stackNat]
  have h := d.valid.stack
  have e := d.valid.aligned.2.2
  have f : frameSize p % 16 = 0 := by cases p <;> decide
  omega

theorem slotNat (d : Data p) {i : Nat} (h : i < stackLimit p) :
    (slot d.b p i).toNat = (d.b.stack p).base.toNat + i :=
  offset_nat d.valid.frame (d := i) (w := 1) h (by decide)

theorem slotAlign (d : Data p) {i : Nat} (h : i < stackLimit p) (h8 : i % 8 = 0) :
    (slot d.b p i).toNat % 8 = 0 := by
  rw [slotNat d h]
  have e := stackAlign d
  have f : p.stack % 8 = 0 := by cases p <;> decide
  omega

theorem slotWithin (d : Data p) {i : Nat} (h : i+8 ≤ stackLimit p) :
    Within ⟨slot d.b p i,8⟩ (d.b.stack p) :=
  inside_offset d.valid.frame (w := 8) h (by decide)

theorem slotBefore (d : Data p) {i j w : Nat} (lo : i+w ≤ j) (hi : j < stackLimit p) :
    (Region.mk (slot d.b p i) w).Disjoint ⟨slot d.b p j,8⟩ := by
  intro x hx hy
  simp only [Region.Contains,slotNat d hi,slotNat d (show i < stackLimit p by omega)] at hx hy
  omega

theorem childWithin (d : Data p) :
    Within ⟨(d.b.stack p).base,p.stack⟩ (d.b.stack p) :=
  ⟨Nat.le_refl _,Nat.add_le_add_left (show p.stack ≤ stackLimit p by cases p <;> decide) _⟩

theorem slotApart (d : Data p) {i : Nat} (lo : p.stack ≤ i) (hi : i < stackLimit p) :
    (Region.mk (slot d.b p i) 8).Disjoint ⟨(d.b.stack p).base,p.stack⟩ := by
  intro x hx hy
  simp only [Region.Contains,slotNat d hi] at hx hy
  omega


end Quic.HistoryReserve.Registered
