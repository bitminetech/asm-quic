import Expected.QuicAckFrameRegions
import Proofs.QuicStreamFreeNested

namespace Quic.AckFrame.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers}

namespace Geometry

variable (g : Geometry p b)
include g


theorem output : b.output.Valid := g.valid _ List.mem_cons_self
theorem record : b.record.Valid := g.valid _ (by simp [Buffers.regions])
theorem outputApart {r} (mem : r ∈ [b.arena, b.stack p, b.code p]) : b.output.Disjoint r :=
  (List.pairwise_cons.mp g.apart).1 r mem

theorem argsValid : b.input.Valid := g.valid _ (by simp [Buffers.regions])
theorem state : b.arena.Valid := g.valid _ (by simp [Buffers.regions])
theorem stack : (b.stack p).Valid := g.valid _ (by simp [Buffers.regions])
theorem code : (b.code p).Valid := g.valid _ (by simp [Buffers.regions])

theorem stateApart {r} (mem : r ∈ [b.stack p, b.code p]) : b.arena.Disjoint r :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 r mem

theorem stackApart : (b.stack p).Disjoint (b.code p) :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).2).1 _
    List.mem_cons_self

omit g in
theorem scratchStack (p : Profile) (b : Buffers) : inside (b.stack p) (b.stackBase p) (writable p) := by
  simp only [inside, Buffers.stack]
  omega

theorem scratch : (b.scratch p).Valid := subvalid g.stack (scratchStack p b)

theorem codeProtected {v} (live : Executable p b v) : untouched p b v := by
  exact ⟨fun hit => g.outputApart (r := b.code p) (by simp) _ hit live,
    fun hit => g.stateApart (r := b.code p) (by simp) _ hit live,
    fun hit => g.stackApart _ (submem (scratchStack p b) hit) live⟩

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

theorem child_nat : (b.childSP p).toNat = (b.fp p).toNat - p.stack := by
  have h := g.below
  unfold writable at h
  have := g.fp_nat
  unfold Buffers.childSP
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem fp_aligned : (b.fp p).toNat % 16 = 0 := by
  have h := g.below
  have := g.stackAlign
  rw [g.fp_nat]
  cases p <;> simp only [writable, frame, Profile.stack] at * <;> omega

theorem child_aligned : (b.childSP p).toNat % 16 = p.stack := by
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

end Geometry

end Quic.AckFrame.Registered
