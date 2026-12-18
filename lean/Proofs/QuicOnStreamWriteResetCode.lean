import Proofs.QuicOnStreamWriteResetFrames

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem subinside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamDrop.Registered (rxWord stackWritable)

set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

variable {p : Profile} {b : Buffers}


theorem Within.stack {r} (h : Within r (b.scratch p)) : Within r (b.stack p) :=
  Geometry.inStack h

namespace Geometry
variable (g : Geometry p b)
include g

theorem arenaStack {r} (h : Within r (b.scratch p)) : b.arena.Disjoint r :=
  fun v a k => g.stateApart (r := b.stack p) (by simp) v a (h.stack.sub k)

theorem arenaText {r} (mem : r ∈ b.images p) : b.arena.Disjoint r :=
  g.stateApart (by simp [mem])

theorem stackText {r t} (h : Within r (b.scratch p)) (mem : t ∈ b.images p) : r.Disjoint t :=
  fun v a k => g.stackApart mem v (h.stack.sub a) k

theorem resetCode : (b.resetBuffers p).code p ∈ b.images p := by
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

theorem dropCode : ((b.resetBuffers p).drop p).code p ∈ b.images p := by
  simp [Buffers.images, StreamResetLocal.Registered.images]

theorem recvCode : ((b.resetBuffers p).receiver p).code p ∈ b.images p := by
  simp [Buffers.images, StreamResetLocal.Registered.images]

theorem freeCode : ((b.resetBuffers p).drop p).callee p ∈ b.images p := by
  simp [Buffers.images, StreamResetLocal.Registered.images]

theorem resetDrop : ((b.resetBuffers p).code p).Disjoint (((b.resetBuffers p).drop p).code p) :=
  List.pairwise_iff_getElem.mp g.images_apart 5 6 (by change _ < 9; decide)
    (by change _ < 9; decide) (by decide)

theorem resetReceive : ((b.resetBuffers p).code p).Disjoint (((b.resetBuffers p).receiver p).code p) :=
  List.pairwise_iff_getElem.mp g.images_apart 5 7 (by change _ < 9; decide) (by change _ < 9; decide) (by decide)

theorem resetFree : ((b.resetBuffers p).code p).Disjoint (((b.resetBuffers p).drop p).callee p) :=
  List.pairwise_iff_getElem.mp g.images_apart 5 8 (by change _ < 9; decide) (by change _ < 9; decide) (by decide)

theorem dropReceive : (((b.resetBuffers p).drop p).code p).Disjoint (((b.resetBuffers p).receiver p).code p) :=
  List.pairwise_iff_getElem.mp g.images_apart 6 7 (by change _ < 9; decide) (by change _ < 9; decide) (by decide)

theorem dropFree : (((b.resetBuffers p).drop p).code p).Disjoint (((b.resetBuffers p).drop p).callee p) :=
  List.pairwise_iff_getElem.mp g.images_apart 6 8 (by change _ < 9; decide) (by change _ < 9; decide) (by decide)

theorem receiveFree : (((b.resetBuffers p).receiver p).code p).Disjoint (((b.resetBuffers p).drop p).callee p) :=
  List.pairwise_iff_getElem.mp g.images_apart 7 8 (by change _ < 9; decide) (by change _ < 9; decide) (by decide)

theorem resetReturn : (b.code p).Contains (b.resetBuffers p).ret := by
  have := g.resumeInside .reset
  cases p <;> exact this

theorem dropReturn : ((b.resetBuffers p).code p).Contains ((b.resetBuffers p).drop p).ret := by
  let d := (StreamResetLocal.Registered.resume p).toNat
  have bound : d + 1 ≤ ((b.resetBuffers p).code p).size := by
    change d + 1 ≤ (StreamResetLocal.Registered.image p).length
    unfold d
    cases p <;> decide +kernel
  have eq := offset_nat (g.executable g.resetCode) bound (by decide)
  have pc : ((b.resetBuffers p).drop p).ret = ((b.resetBuffers p).code p).base + BitVec.ofNat 64 d := by cases p <;> rfl
  unfold Region.Contains
  rw [pc, eq]
  omega

theorem recvReturn : (((b.resetBuffers p).drop p).code p).Contains ((b.resetBuffers p).receiver p).ret := by
  let d := (StreamDrop.Registered.rxReturn p).toNat
  have bound : d + 1 ≤ (((b.resetBuffers p).drop p).code p).size := by
    change d + 1 ≤ (StreamDrop.Registered.fetchImage p).length
    unfold d
    cases p <;> decide +kernel
  have eq := offset_nat (g.executable g.dropCode) bound (by decide)
  have pc : ((b.resetBuffers p).receiver p).ret = (((b.resetBuffers p).drop p).code p).base + BitVec.ofNat 64 d := by cases p <;> rfl
  unfold Region.Contains
  rw [pc, eq]
  omega

theorem offsetStack {r} (h : r ∈ [(b.resetBuffers p).stackRead p, ((b.resetBuffers p).drop p).stackRead p, ((b.resetBuffers p).receiver p).stackRead p]) :
    (b.resetBuffers p).offsetRegion.Disjoint r := by
  apply apart_symm
  apply disjoint_of_end
  change _ ≤ (b.locator p).toNat
  rw [g.locator.2.1]
  exact Nat.le_trans (g.resetFrames.below _ h) (Nat.le_add_right _ _)

end Geometry

end Quic.OnStreamWrite.Registered
