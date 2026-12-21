import Proofs.QuicFrameAckRISCV64PairGuest

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.Vget (relativeAddress)
open Quic.TPRead (Stores)
open PairCall (stack output)
open Quic.V2.RISCV64 (Guest Grants slot outAt savePhys)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {wire : Wire}
  {i n : Nat} {v : Address}

theorem pairSlot (g : Geometry .linuxRV a.b) (s : RAMMachine) (fit : i+n ≤ 160) (pos : 0 < n) :
    inside (a.b.scratch .linuxRV) (slot (pairGuest a s) i) n ∧
    (slot (pairGuest a s) i).toNat = (stack .linuxRV a.b).base.toNat + i :=
  PairCall.framePart (i := i) g fit pos

theorem pairDest (g : Geometry .linuxRV a.b) (s : RAMMachine) (fit : i+n ≤ 24) (pos : 0 < n) :
    inside (a.b.scratch .linuxRV) (outAt (pairGuest a s) i) n ∧
    (outAt (pairGuest a s) i).toNat = (arg .linuxRV a.b 24).toNat + i :=
  ⟨subinside (PairCall.outputHit g) (inside_offset (PairCall.outputValid g) fit pos),
    offset_nat (PairCall.outputValid g) fit pos⟩

theorem pairByte (g : Geometry .linuxRV a.b) (ok : V2.RISCV64.writable (pairGuest a s) v) :
    canWrite a.b v 1 ∧ ((stack .linuxRV a.b).Contains v ∨ (output .linuxRV a.b).Contains v) := by
  rcases ok with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · exact ⟨⟨by decide,Nat.mod_one _,.inr (.inr (.inr (pairSlot (i := i) g s hi (by decide)).1))⟩,
      .inl (offset_in (PairCall.stackValid g) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi)⟩
  · exact ⟨⟨by decide,Nat.mod_one _,.inr (.inr (.inr (pairDest (i := i) g s hi (by decide)).1))⟩,
      .inr (offset_in (PairCall.outputValid g) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi)⟩

theorem pairWord (g : Geometry .linuxRV a.b) (ok : V2.RISCV64.writer (pairGuest a s) v) :
    canWrite a.b v 8 := by
  have al : (stack .linuxRV a.b).base.toNat % 16 = 0 := PairCall.frameAlign g
  have addr := g.argNat (i := 24) (by decide)
  have base := g.slot_aligned
  rcases ok with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · obtain ⟨hit,pos⟩ := pairSlot (i := 8 * i) (n := 8) g s (by omega) (by decide)
    exact ⟨by decide,by rw [pos];omega,.inr (.inr (.inr hit))⟩
  · obtain ⟨hit,pos⟩ := pairDest (i := 8 * i) (n := 8) g s (by omega) (by decide)
    exact ⟨by decide,by rw [pos];omega,.inr (.inr (.inr hit))⟩

theorem pairInjective (e : Loaded l a) {q : Address}
    (ok : V2.RISCV64.writable (pairGuest a s) v) (eq : a.physical v = a.physical q) : v = q := by
  have hit := (pairByte e.geometry ok).1
  simpa using e.writeInjective v q 1 hit 0 (by decide) (by simpa using eq)

theorem pairOutside (e : Loaded l a) (s : RAMMachine)
    (ns : ¬ (stack .linuxRV a.b).Contains v) (no : ¬ (output .linuxRV a.b).Contains v) :
    V2.RISCV64.Outside (pairGuest a s) 24 (a.physical v).toNat := by
  have avoid (q : Address) (ok : V2.RISCV64.writable (pairGuest a s) q)
      (eq : (a.physical v).toNat = (a.physical q).toNat) : False := by
    have same := pairInjective e ok (BitVec.eq_of_toNat_eq eq.symm)
    subst q
    exact ((pairByte e.geometry ok).2).elim ns no
  exact ⟨fun i hi => avoid _ (.inl ⟨i,hi,rfl⟩),fun i hi => avoid _ (.inr ⟨i,hi,rfl⟩)⟩

theorem pairFixed (e : Loaded l a) (s : RAMMachine) (fixed : a.footprint i) :
    V2.RISCV64.Outside (pairGuest a s) 24 i := by
  have avoid (q : Address) (ok : V2.RISCV64.writable (pairGuest a s) q)
      (eq : i = (a.physical q).toNat) : False := by
    subst i
    exact e.writesApart q 1 (pairByte e.geometry ok).1 0 (by decide) (by simpa using fixed)
  exact ⟨fun i hi => avoid _ (.inl ⟨i,hi,rfl⟩),fun i hi => avoid _ (.inr ⟨i,hi,rfl⟩)⟩

theorem pairPlatform (e : Loaded l a) (h : CallFrame a s) (f : V2.RISCV64.Frame (pairGuest a s) t) :
    PlatformFrame a t := by
  refine ⟨fun r no => (h.regs r no).trans (f.regs r ?_).symm,
    fun i hi => (h.ram i hi).trans (f.ram i (pairFixed e s hi)).symm,h.retains.trans f.retains⟩
  rintro (scratch|saved)
  · exact no (.inl (.inl scratch))
  · exact no (.inr saved)

theorem PairReady.pairRead (h : PairReady a s wire) (g : Geometry .linuxRV a.b)
    (ok : V2.RISCV64.readable (pairGuest a s) v n) : canRead a.b v n := by
  have bound := h.bound
  have scratch (q : Address) (w : Nat) (sz : w = 1 ∨ w = 8) (al : q.toNat%w = 0)
      (hit : inside (a.b.scratch .linuxRV) q w) : canRead a.b q w :=
    ⟨by omega,al,.inr (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) hit))))⟩
  rcases ok with ⟨rfl,rfl⟩|⟨rfl,j,hj,rfl⟩|⟨rfl,j,hj,rfl⟩|⟨rfl,j,hj,rfl⟩
  · exact scratch _ 8 (by decide) (PairCall.argumentRegions g wire).2.1.1
      (g.slot_part (i := 16) (by decide) (by decide)).1
  · exact scratch _ 1 (by decide) (Nat.mod_one _) (g.slot_part (i := j) (by omega) (by omega)).1
  · exact scratch _ 8 (by decide) (pairWord (s := s) g (.inl ⟨j,hj,rfl⟩)).2.1
      (pairSlot (i := 8*j) g s (by omega) (by decide)).1
  · exact scratch _ 1 (by decide) (Nat.mod_one _) (pairSlot (i := 112+j) g s (by omega) (by decide)).1

end Quic.FrameAck.RISCV64
