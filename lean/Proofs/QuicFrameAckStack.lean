import Expected.QuicFrameAckContract
import Proofs.QuicStreamFreeNested

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers}

namespace Geometry

variable (g : Geometry p b)
include g


theorem workspace : b.workspace.Valid := g.valid _ (by simp [Buffers.regions,Buffers.exclusive])
theorem output : b.output.Valid := g.valid _ (by simp [Buffers.regions,Buffers.exclusive])
theorem input : b.input.Valid := g.valid _ (by simp [Buffers.regions])
theorem stack : (b.stack p).Valid := g.valid _ (by simp [Buffers.regions,Buffers.exclusive])
theorem code : (b.code p).Valid := g.valid _ (by simp [Buffers.regions])
theorem state : b.state.Valid := g.valid _ (by simp [Buffers.regions,Buffers.exclusive])

theorem args : b.args.Valid := g.valid _ (by simp [Buffers.regions])

omit g in
theorem scratchStack (p : Profile) (b : Buffers) : inside (b.stack p) (b.stackBase p) (writable p) := by
  simp only [inside, Buffers.stack]
  omega

theorem scratch : (b.scratch p).Valid := subvalid g.stack (scratchStack p b)

theorem connection_nat : b.connection.toNat = b.arena.toNat + b.conn := by
  have := g.conn
  have valid := g.state
  simp only [Region.Valid,Buffers.state] at valid
  rw [Buffers.connection,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem protectedRead {r : Region} (mem : r ∈ [b.code p,b.args,b.input])
    {v} (live : r.Contains v) : untouched p b v := by
  intro s hs hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact g.separateReads _ (by simp [Buffers.exclusive]) _ mem v hit live
  · exact g.separateReads _ (by simp [Buffers.exclusive]) _ mem v hit live
  · exact g.separateReads _ (by simp [Buffers.exclusive]) _ mem v hit live
  · exact g.separateReads (b.stack p) (by simp [Buffers.exclusive]) _ mem v
      (submem (scratchStack p b) hit) live

theorem codeProtected {v} (live : (b.code p).Contains v) : untouched p b v :=
  g.protectedRead List.mem_cons_self live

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

theorem child_nat : (b.stackBase p).toNat = (b.fp p).toNat - depth p := by
  rw [g.stack_nat,g.fp_nat,writable,Nat.sub_sub]

theorem fp_aligned : (b.fp p).toNat % 16 = 0 := by
  have h := g.below
  have := g.stackAlign
  rw [g.fp_nat]
  cases p <;> simp only [writable, frame, depth, OnAck.Registered.writable, OnAck.Registered.frame, OnAck.Registered.depth, DetectLoss.Registered.totalSize, DetectLoss.Registered.ownSize, RecordGone.Registered.totalSize, RecordGone.Registered.ownSize, RefAcked.Registered.totalSize, RefAcked.Registered.ownSize, StreamAcked.Registered.totalSize, StreamAcked.Registered.ownSize, StreamLoss.Registered.stackLimit, Profile.stack] at * <;> omega

theorem child_aligned : (b.stackBase p).toNat % 16 = p.stack := by
  have h := g.below
  have := g.fp_nat
  have := g.fp_aligned
  rw [g.child_nat]
  cases p <;> simp only [writable, frame, depth, OnAck.Registered.writable, OnAck.Registered.frame, OnAck.Registered.depth, DetectLoss.Registered.totalSize, DetectLoss.Registered.ownSize, RecordGone.Registered.totalSize, RecordGone.Registered.ownSize, RefAcked.Registered.totalSize, RefAcked.Registered.ownSize, StreamAcked.Registered.totalSize, StreamAcked.Registered.ownSize, StreamLoss.Registered.stackLimit, Profile.stack] at * <;> omega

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

theorem nested_sp : (b.fp p - BitVec.ofNat 64 p.stack).toNat =
    (b.fp p).toNat - p.stack := by
  have bound := g.below
  have eq := g.fp_nat
  unfold writable depth at bound
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem nested_aligned : (b.fp p - BitVec.ofNat 64 p.stack).toNat % 16 = p.stack := by
  have bound := g.below
  have eq := g.fp_nat
  have align := g.fp_aligned
  unfold writable depth at bound
  rw [g.nested_sp]
  cases p <;> simp only [Profile.stack] at * <;> omega

end Geometry

end Quic.FrameAck.Registered
