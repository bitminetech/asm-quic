import Proofs.QuicStreamNewRISCV64Finish

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Access)
variable {profile : Profile} {p : Buffers} {l : Layout}

private theorem noneAllowed : ∀ x ∈ ([] : List (Access × Address × Nat)), Permitted profile p x :=
  by simp

private theorem allowed {x : Access × Address × Nat} (ok : Permitted profile p x) :
    ∀ y ∈ [x], Permitted profile p y := by simpa

theorem allocLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (allocLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 52) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 54) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 56) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem branchLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (branchLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 60) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem prepareLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (prepareLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 116) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 118) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem flagsTestLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (flagsTestLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 120) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem creditTestLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (creditTestLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 152) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem connLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (connLog p) := by
  refine Scoped.cons (g.event .conn (d := 0) (w := 4) (by rw [sz.conn]; decide) (by decide) (allowed (x := (.read, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 112 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 112) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .conn (d := 2) (w := 2) (by rw [sz.conn]; decide) (by decide) (allowed (x := (.read, p.state + 912, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 912) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .conn (d := 4) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 6) (w := 2) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 8) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 10) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 14) (w := 2) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 16) (w := 4) (by rw [sz.conn]; decide) (by decide) (allowed (x := (.write, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 120 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 120) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .conn (d := 18) (w := 2) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 20) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem connectLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (connectLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 28) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 30) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem pushLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (pushLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 0) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 2) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 0, 8)) ?_)) ?_
  · have eq : frameBase p + 0 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 0) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 4) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 8, 8)) ?_)) ?_
  · have eq : frameBase p + 8 = p.stackBase profile + BitVec.ofNat 64 8 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 8) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 6) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 16, 8)) ?_)) ?_
  · have eq : frameBase p + 16 = p.stackBase profile + BitVec.ofNat 64 16 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 16) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 8) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 24, 8)) ?_)) ?_
  · have eq : frameBase p + 24 = p.stackBase profile + BitVec.ofNat 64 24 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 24) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 10) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 32, 8)) ?_)) ?_
  · have eq : frameBase p + 32 = p.stackBase profile + BitVec.ofNat 64 32 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 32) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 12) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 40, 8)) ?_)) ?_
  · have eq : frameBase p + 40 = p.stackBase profile + BitVec.ofNat 64 40 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 40) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 14) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 48, 8)) ?_)) ?_
  · have eq : frameBase p + 48 = p.stackBase profile + BitVec.ofNat 64 48 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 48) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 16) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 56, 8)) ?_)) ?_
  · have eq : frameBase p + 56 = p.stackBase profile + BitVec.ofNat 64 56 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 56) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 18) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 64, 8)) ?_)) ?_
  · have eq : frameBase p + 64 = p.stackBase profile + BitVec.ofNat 64 64 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 64) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 20) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 72, 8)) ?_)) ?_
  · have eq : frameBase p + 72 = p.stackBase profile + BitVec.ofNat 64 72 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 72) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 22) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 80, 8)) ?_)) ?_
  · have eq : frameBase p + 80 = p.stackBase profile + BitVec.ofNat 64 80 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 80) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 24) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 88, 8)) ?_)) ?_
  · have eq : frameBase p + 88 = p.stackBase profile + BitVec.ofNat 64 88 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 88) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 26) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 96, 8)) ?_)) ?_
  · have eq : frameBase p + 96 = p.stackBase profile + BitVec.ofNat 64 96 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 96) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem exitLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (exitLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 200) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 0, 8)) ?_)) ?_
  · have eq : frameBase p + 0 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 0) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 202) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 8, 8)) ?_)) ?_
  · have eq : frameBase p + 8 = p.stackBase profile + BitVec.ofNat 64 8 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 8) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 204) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 16, 8)) ?_)) ?_
  · have eq : frameBase p + 16 = p.stackBase profile + BitVec.ofNat 64 16 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 16) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 206) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 24, 8)) ?_)) ?_
  · have eq : frameBase p + 24 = p.stackBase profile + BitVec.ofNat 64 24 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 24) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 208) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 32, 8)) ?_)) ?_
  · have eq : frameBase p + 32 = p.stackBase profile + BitVec.ofNat 64 32 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 32) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 210) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 40, 8)) ?_)) ?_
  · have eq : frameBase p + 40 = p.stackBase profile + BitVec.ofNat 64 40 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 40) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 212) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 48, 8)) ?_)) ?_
  · have eq : frameBase p + 48 = p.stackBase profile + BitVec.ofNat 64 48 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 48) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 214) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 56, 8)) ?_)) ?_
  · have eq : frameBase p + 56 = p.stackBase profile + BitVec.ofNat 64 56 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 56) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 216) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 64, 8)) ?_)) ?_
  · have eq : frameBase p + 64 = p.stackBase profile + BitVec.ofNat 64 64 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 64) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 218) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 72, 8)) ?_)) ?_
  · have eq : frameBase p + 72 = p.stackBase profile + BitVec.ofNat 64 72 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 72) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 220) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 80, 8)) ?_)) ?_
  · have eq : frameBase p + 80 = p.stackBase profile + BitVec.ofNat 64 80 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 80) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 222) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 88, 8)) ?_)) ?_
  · have eq : frameBase p + 88 = p.stackBase profile + BitVec.ofNat 64 88 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 88) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 224) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 96, 8)) ?_)) ?_
  · have eq : frameBase p + 96 = p.stackBase profile + BitVec.ofNat 64 96 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 96) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 226) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 228) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem successLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (successLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 198) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem identityLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (identityLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 102) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.offset + 8, 8)) ?_)) ?_
  · have eq : (p.offset + 8).toNat = p.offset.toNat + 8 :=
      Quic.HeapAlloc.Registered.offset_nat g.offsetValid (d := 8) (w := 8)
        (by change 8 + 8 ≤ 24; decide) (by decide)
    apply Or.inr; apply Or.inl
    unfold inside Buffers.offsetRegion
    simp only [eq]
    omega
  refine Scoped.cons (g.event .wrapper (d := 104) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.offset + 16, 8)) ?_)) ?_
  · have eq : (p.offset + 16).toNat = p.offset.toNat + 16 :=
      Quic.HeapAlloc.Registered.offset_nat g.offsetValid (d := 16) (w := 8)
        (by change 16 + 8 ≤ 24; decide) (by decide)
    apply Or.inr; apply Or.inl
    unfold inside Buffers.offsetRegion
    simp only [eq]
    omega
  refine Scoped.cons (g.event .wrapper (d := 108) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 32, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 32) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem tagLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (tagLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 112) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 40, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 40) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem oriLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (oriLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 122) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem flagsLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (flagsLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 126) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 48, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 48) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem finalSizeLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (finalSizeLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 130) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 132) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 328, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 328) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem receiveLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (receiveLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 136) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.state + 128, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 128) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 140) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 336, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 336) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem pointerLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (pointerLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 62) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.offset, 8)) ?_)) ?_
  · exact Or.inr (Or.inl ⟨Nat.le_refl _, by change p.offset.toNat + 8 ≤ p.offset.toNat + 24; omega⟩)
  refine Scoped.cons (g.event .wrapper (d := 64) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 66) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 120 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 120) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 68) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 70) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem ownerLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (ownerLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 88) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 120 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 120) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 90) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 8, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 8) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem generationLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (generationLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 94) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, ptr p l.base.conn, 4)) ?_)) ?_
  · exact Or.inl (g.state (off := l.base.conn) (w := 4) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 98) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 16, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 16) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem connStageLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (connStageLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 74) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 112 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 112) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem indexStageLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (indexStageLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 174) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 112 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 112) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem directLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (directLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 144) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 148) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, ptr p l.base.conn + 2064, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.base.conn) (d := 2064) (w := 8) (by have := room.connection; omega) (by decide))
  exact Scoped.empty

theorem pendingLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (pendingLog p l) := by
  refine Scoped.cons (g.event .wrapper (d := 154) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, ptr p l.base.conn + 2072, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.base.conn) (d := 2072) (w := 8) (by have := room.connection; omega) (by decide))
  exact Scoped.empty

theorem creditLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (creditLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 158) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 120, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 120) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem priorLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (priorLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 162) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, ptr p l.base.conn + 2184, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.base.conn) (d := 2184) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 166) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 24, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 24) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem relativeLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (relativeLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 170) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem publishLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (publishLog p l) := by
  refine Scoped.cons (g.event .wrapper (d := 188) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 120 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 120) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 190) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 194) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p l.base.conn + 2184, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.base.conn) (d := 2184) (w := 8) (by have := room.connection; omega) (by decide))
  exact Scoped.empty

theorem connCall_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (connCall p) := by
  refine Scoped.cons (g.event .wrapper (d := 76) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 80) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 82) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 84) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem indexCall_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (indexCall p) := by
  refine Scoped.cons (g.event .wrapper (d := 176) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 180) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 182) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 184) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem strideLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (strideLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 50) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 112 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 112) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem indexLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (indexLog p) := by
  refine Scoped.cons (g.event .index (d := 0) (w := 4) (by rw [sz.index]; decide) (by decide) (allowed (x := (.read, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 112 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 112) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .index (d := 2) (w := 2) (by rw [sz.index]; decide) (by decide) (allowed (x := (.read, p.state + 928, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 928) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .index (d := 4) (w := 4) (by rw [sz.index]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .index (d := 6) (w := 4) (by rw [sz.index]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .index (d := 10) (w := 4) (by rw [sz.index]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .index (d := 14) (w := 4) (by rw [sz.index]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .index (d := 18) (w := 2) (by rw [sz.index]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .index (d := 20) (w := 4) (by rw [sz.index]; decide) (by decide) (allowed (x := (.write, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 120 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 120) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .index (d := 22) (w := 2) (by rw [sz.index]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .index (d := 24) (w := 4) (by rw [sz.index]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem tableLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (tableLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 32) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.state + 928, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 928) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 36) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 40) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 42) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 46) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

end Quic.StreamNew.RISCV64
