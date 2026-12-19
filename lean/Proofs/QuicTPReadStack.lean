import Expected.QuicTPReadContract
import Proofs.QuicStreamFreeNested

namespace Quic.TPRead.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers}

namespace Geometry

variable (g : Geometry p b)
include g


theorem record : b.record.Valid := g.valid _ List.mem_cons_self
theorem recordApart {r} (mem : r ∈ [b.input,b.stack p,b.code p]) : b.record.Disjoint r :=
  (List.pairwise_cons.mp g.apart).1 r mem

theorem input : b.input.Valid := g.valid _ (by simp [Buffers.regions])
theorem stack : (b.stack p).Valid := g.valid _ (by simp [Buffers.regions])
theorem code : (b.code p).Valid := g.valid _ (by simp [Buffers.regions])

theorem inputApart {r} (mem : r ∈ [b.stack p,b.code p]) : b.input.Disjoint r :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 r mem

theorem stackApart : (b.stack p).Disjoint (b.code p) :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).2).1 _
    List.mem_cons_self

omit g in
theorem scratchStack (p : Profile) (b : Buffers) : inside (b.stack p) (b.stackBase p) (writable p) := by
  simp only [inside, Buffers.stack]
  omega

theorem scratch : (b.scratch p).Valid := subvalid g.stack (scratchStack p b)

theorem codeProtected {v} (live : (b.code p).Contains v) : untouched p b v :=
  ⟨fun hit => g.recordApart (r := b.code p) (by simp) _ hit live,
   fun hit => g.stackApart _ (submem (scratchStack p b) hit) live⟩

theorem inputProtected {v} (live : b.input.Contains v) : untouched p b v :=
  ⟨fun hit => g.recordApart (r := b.input) (by simp) _ hit live,
   fun hit => g.inputApart (r := b.stack p) (by simp) _ live (submem (scratchStack p b) hit)⟩

theorem stack_nat : (b.stackBase p).toNat = b.sp.toNat - writable p := by
  have := g.below
  have := BitVec.isLt b.sp
  unfold Buffers.stackBase
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem fp_nat : (b.fp p).toNat = b.sp.toNat - frame p := by
  have h := g.below
  unfold writable at h
  unfold Buffers.fp
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem child_nat : (b.stackBase p).toNat = (b.fp p).toNat - p.stack := by
  rw [g.stack_nat,g.fp_nat,writable,Nat.sub_sub]

theorem fp_aligned : (b.fp p).toNat % 16 = 0 := by
  have h := g.below
  have := g.stackAlign
  rw [g.fp_nat]
  cases p <;> simp only [writable, frame, Profile.stack] at * <;> omega

theorem child_aligned : (b.stackBase p).toNat % 16 = p.stack := by
  have h := g.below
  have := g.fp_nat
  have := g.fp_aligned
  rw [g.child_nat]
  cases p <;> simp only [writable, frame, Profile.stack] at * <;> omega

theorem frameValid : (Region.mk (b.fp p) (frame p)).Valid := by
  have := g.fp_nat
  have := g.below
  simp only [Region.Valid, writable] at *
  omega

theorem frameWord {off w : Nat} (fit : off + w ≤ frame p) (pos : 0 < w) :
    inside (b.scratch p) (b.fp p + BitVec.ofNat 64 off) w := by
  have eq := offset_nat g.frameValid fit pos
  have lo := g.stack_nat
  have hi := g.fp_nat
  have := g.below
  simp only [inside, Buffers.scratch, writable] at *
  omega

theorem stageWritable : inside (b.scratch p) (b.stage p) 88 :=
  g.frameWord (by cases p <;> decide) (by decide)

theorem stage_nat : (b.stage p).toNat = (b.fp p).toNat + stageOffset p :=
  offset_nat g.frameValid (w := 88) (by change stageOffset p + 88 ≤ frame p; cases p <;> decide) (by decide)

theorem stage_aligned : (b.stage p).toNat % 16 = 0 := by
  rw [g.stage_nat]
  have h := g.fp_aligned
  cases p <;> simp only [stageOffset] <;> omega

theorem stage_clear : (b.fp p).toNat + (stageOffset p - 64) + 64 ≤ (b.stage p).toNat := by
  rw [g.stage_nat]
  cases p <;> simp only [stageOffset] <;> omega

end Geometry

end Quic.TPRead.Registered
