import Expected.QuicOnAckStack
import Expected.QuicOnAckContract
import Proofs.QuicStreamFreeNested

namespace Quic.OnAck.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers}

namespace Geometry

variable (g : Geometry p b)
include g

theorem pairs : b.pairs.Valid := g.valid _ (by simp [Buffers.regions])
theorem code : (b.code p).Valid := g.valid _ (by simp [Buffers.regions])
theorem args : b.args.Valid := g.valid _ (by simp [Buffers.regions])

theorem protectedRead {r : Region} (mem : r ∈ [b.code p,b.args,b.pairs])
    {v} (live : r.Contains v) : untouched p b v :=
  ⟨fun hit => g.separateReads _ (by simp [Buffers.exclusive]) _ mem v hit live,
   fun hit => g.separateReads (b.stack p) (by simp [Buffers.exclusive]) _ mem v
     (submem (scratchStack p b) hit) live⟩

theorem codeProtected {v} (live : (b.code p).Contains v) : untouched p b v :=
  g.protectedRead List.mem_cons_self live

theorem child_nat : (b.stackBase p).toNat = (b.fp p).toNat - depth p := by
  rw [g.stack_nat,g.fp_nat,writable,Nat.sub_sub]

theorem fp_aligned : (b.fp p).toNat % 16 = 0 := by
  have h := g.below
  have := g.stackAlign
  rw [g.fp_nat]
  cases p <;> simp only [writable, frame, depth, DetectLoss.Registered.totalSize, DetectLoss.Registered.ownSize, RecordGone.Registered.totalSize, RecordGone.Registered.ownSize, RefAcked.Registered.totalSize, RefAcked.Registered.ownSize, StreamAcked.Registered.totalSize, StreamAcked.Registered.ownSize, StreamLoss.Registered.stackLimit, Profile.stack] at * <;> omega

theorem child_aligned : (b.stackBase p).toNat % 16 = p.stack := by
  have h := g.below
  have := g.fp_nat
  have := g.fp_aligned
  rw [g.child_nat]
  cases p <;> simp only [writable, frame, depth, DetectLoss.Registered.totalSize, DetectLoss.Registered.ownSize, RecordGone.Registered.totalSize, RecordGone.Registered.ownSize, RefAcked.Registered.totalSize, RefAcked.Registered.ownSize, StreamAcked.Registered.totalSize, StreamAcked.Registered.ownSize, StreamLoss.Registered.stackLimit, Profile.stack] at * <;> omega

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

theorem nested_aligned : (b.fp p - BitVec.ofNat 64 p.stack).toNat % 16 = p.stack := by
  have bound := g.below
  have eq := g.fp_nat
  have align := g.fp_aligned
  unfold writable depth at bound
  rw [g.nested_sp]
  cases p <;> simp only [Profile.stack] at * <;> omega

end Geometry

end Quic.OnAck.Registered
