import Proofs.QuicAckFrameSaving
import Proofs.QuicAckFrameBinding

namespace Quic.AckFrame.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem subinside wordAt)

def workOffset : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 0
  | .linuxRV => 112
  | _ => 16

theorem work_eq (b : Buffers) (p : Profile) :
    b.work p = b.fp p + BitVec.ofNat 64 (workOffset p) := by cases p <;> rfl

def Buffers.cap (b : Buffers) (p : Profile) := b.work p + 8
def Buffers.out (b : Buffers) (p : Profile) := b.work p + 16
def Buffers.wire (b : Buffers) (p : Profile) := b.work p + 24
def Buffers.cursor (b : Buffers) (p : Profile) := b.work p + 32

variable {p : Profile} {b : Buffers} {v : Address} {n : Nat}
namespace Geometry
variable (g : Geometry p b)
include g

theorem workArea : inside (b.scratch p) (b.work p) 40 := by
  rw [work_eq]
  exact g.frameWord (by cases p <;> decide) (by decide)

theorem workValid : (Region.mk (b.work p) 40).Valid := subvalid g.scratch g.workArea

theorem work_nat : (b.work p).toNat = (b.fp p).toNat + workOffset p := by
  rw [work_eq]
  exact offset_nat g.frameValid (w := 40) (by change workOffset p + 40 ≤ frame p; cases p <;> decide) (by decide)

theorem slotNat {i : Nat} (fit : i < 40) :
    (b.work p + BitVec.ofNat 64 i).toNat = (b.work p).toNat + i :=
  offset_nat g.workValid (d := i) (w := 1) fit (by decide)

theorem workCell {i : Nat} (fit : i+8 ≤ 40) (align : i % 8 = 0) :
    Cell p b (b.work p + BitVec.ofNat 64 i) := by
  apply g.cell (d := workOffset p + i)
  · rw [work_eq,BitVec.ofNat_add,BitVec.add_assoc]
  · cases p <;> simp only [workOffset,frame] <;> omega
  · cases p <;> simp only [workOffset] <;> omega

theorem valueCell : Cell p b (b.work p) := by simpa using g.workCell (i := 0) (by decide) rfl
theorem capCell : Cell p b (b.cap p) := g.workCell (i := 8) (by decide) rfl
theorem outCell : Cell p b (b.out p) := g.workCell (i := 16) (by decide) rfl
theorem wireCell : Cell p b (b.wire p) := g.workCell (i := 24) (by decide) rfl
theorem cursorCell : Cell p b (b.cursor p) := g.workCell (i := 32) (by decide) rfl

theorem outArea : inside (b.scratch p) (b.out p) 16 :=
  subinside g.workArea (inside_offset g.workValid (d := 16) (w := 16) (by change 16+16 ≤ 40; decide) (by decide))

theorem outValid : (Region.mk (b.out p) 16).Valid := subvalid g.scratch g.outArea

theorem capNat : (b.cap p).toNat = (b.work p).toNat + 8 := g.slotNat (i := 8) (by decide)
theorem outNat : (b.out p).toNat = (b.work p).toNat + 16 := g.slotNat (i := 16) (by decide)
theorem wireNat : (b.wire p).toNat = (b.work p).toNat + 24 := g.slotNat (i := 24) (by decide)
theorem cursorNat : (b.cursor p).toNat = (b.work p).toNat + 32 := g.slotNat (i := 32) (by decide)

theorem valueApart : (Region.mk (b.work p) 8).Disjoint ⟨b.out p,16⟩ := by
  have := g.outNat
  intro v h k
  simp only [Region.Contains] at h k
  omega

theorem capApart : (Region.mk (b.cap p) 8).Disjoint ⟨b.out p,16⟩ := by
  have := g.outNat
  have := g.capNat
  intro v h k
  simp only [Region.Contains] at h k
  omega

theorem outCode (sub : inside (b.code p) v n) :
    (Region.mk (b.out p) 16).Disjoint ⟨v,n⟩ :=
  fun _ hit live => g.stackApart _ (submem (inStack g.outArea) hit) (submem sub live)

end Geometry

end Quic.AckFrame.Registered
