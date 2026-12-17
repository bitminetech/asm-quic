import Proofs.QuicStreamNewARM64Finish

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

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
  refine Scoped.cons (g.event .wrapper (d := 60) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 64) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 68) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem branchLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (branchLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 72) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem flagsLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (flagsLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 140) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 144) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 148) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 152) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 48, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 48) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem connLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (connLog p) := by
  refine Scoped.cons (g.event .conn (d := 0) (w := 4) (by rw [sz.conn]; decide) (by decide) (allowed (x := (.read, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 96 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 96) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .conn (d := 4) (w := 4) (by rw [sz.conn]; decide) (by decide) (allowed (x := (.read, p.state + 912, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 912) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .conn (d := 8) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 12) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 16) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 20) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 24) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 28) (w := 4) (by rw [sz.conn]; decide) (by decide) (allowed (x := (.write, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 104 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 104) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .conn (d := 32) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 36) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem connectLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (connectLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 28) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 32) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem pushLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (pushLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 0) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 0, 16)) ?_)) ?_
  · have eq : frameBase p + 0 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 0) (w := 16) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 4) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 8) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 16, 16)) ?_)) ?_
  · have eq : frameBase p + 16 = p.stackBase profile + BitVec.ofNat 64 16 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 16) (w := 16) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 12) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 32, 16)) ?_)) ?_
  · have eq : frameBase p + 32 = p.stackBase profile + BitVec.ofNat 64 32 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 32) (w := 16) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 16) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 48, 16)) ?_)) ?_
  · have eq : frameBase p + 48 = p.stackBase profile + BitVec.ofNat 64 48 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 48) (w := 16) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 20) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 64, 16)) ?_)) ?_
  · have eq : frameBase p + 64 = p.stackBase profile + BitVec.ofNat 64 64 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 64) (w := 16) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 24) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 80, 16)) ?_)) ?_
  · have eq : frameBase p + 80 = p.stackBase profile + BitVec.ofNat 64 80 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 80) (w := 16) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem exitLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (exitLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 232) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 80, 16)) ?_)) ?_
  · have eq : frameBase p + 80 = p.stackBase profile + BitVec.ofNat 64 80 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 80) (w := 16) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 236) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 64, 16)) ?_)) ?_
  · have eq : frameBase p + 64 = p.stackBase profile + BitVec.ofNat 64 64 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 64) (w := 16) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 240) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 48, 16)) ?_)) ?_
  · have eq : frameBase p + 48 = p.stackBase profile + BitVec.ofNat 64 48 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 48) (w := 16) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 244) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 32, 16)) ?_)) ?_
  · have eq : frameBase p + 32 = p.stackBase profile + BitVec.ofNat 64 32 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 32) (w := 16) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 248) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 16, 16)) ?_)) ?_
  · have eq : frameBase p + 16 = p.stackBase profile + BitVec.ofNat 64 16 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 16) (w := 16) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 252) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 0, 16)) ?_)) ?_
  · have eq : frameBase p + 0 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 0) (w := 16) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 256) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem successLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (successLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 228) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem identityLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (identityLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 132) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.offset + 8, 16)) ?_)) ?_
  · have eq : (p.offset + 8).toNat = p.offset.toNat + 8 :=
      Quic.HeapAlloc.Registered.offset_nat g.offsetValid (d := 8) (w := 16)
        (by change 8 + 16 ≤ 24; decide) (by decide)
    apply Or.inr; apply Or.inl
    unfold inside Buffers.offsetRegion
    simp only [eq]
    omega
  refine Scoped.cons (g.event .wrapper (d := 136) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 32, 16)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 32) (w := 16) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem finalSizeLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (finalSizeLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 156) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 160) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 328, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 328) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem receiveLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (receiveLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 164) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.state + 128, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 128) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 168) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 336, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 336) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem pointerLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (pointerLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 76) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.offset, 8)) ?_)) ?_
  · exact Or.inr (Or.inl ⟨Nat.le_refl _, by change p.offset.toNat + 8 ≤ p.offset.toNat + 24; omega⟩)
  refine Scoped.cons (g.event .wrapper (d := 80) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 84) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 104 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 104) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 88) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 92) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem ownerLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (ownerLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 116) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 104 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 104) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 120) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 8, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 8) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem generationLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (generationLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 124) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, ptr p l.base.conn, 4)) ?_)) ?_
  · exact Or.inl (g.state (off := l.base.conn) (w := 4) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 128) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 16, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 16) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem connStageLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (connStageLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 96) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 96 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 96) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem indexStageLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (indexStageLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 200) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 96 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 96) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem creditLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (creditLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 172) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, ptr p l.base.conn + 2064, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.base.conn) (d := 2064) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 176) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, ptr p l.base.conn + 2072, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.base.conn) (d := 2072) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 180) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 184) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 120, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 120) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem priorLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (priorLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 188) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, ptr p l.base.conn + 2184, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.base.conn) (d := 2184) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 192) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 24, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 24) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem relativeLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (relativeLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 196) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem publishLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (publishLog p l) := by
  refine Scoped.cons (g.event .wrapper (d := 220) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 104 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 104) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 224) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p l.base.conn + 2184, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.base.conn) (d := 2184) (w := 8) (by have := room.connection; omega) (by decide))
  exact Scoped.empty

theorem connCall_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (connCall p) := by
  refine Scoped.cons (g.event .wrapper (d := 100) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 104) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 108) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 112) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem indexCall_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (indexCall p) := by
  refine Scoped.cons (g.event .wrapper (d := 204) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 208) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 212) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 216) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem strideLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (strideLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 56) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 96 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 96) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem indexLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (indexLog p) := by
  refine Scoped.cons (g.event .index (d := 0) (w := 4) (by rw [sz.index]; decide) (by decide) (allowed (x := (.read, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 96 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 96) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .index (d := 4) (w := 4) (by rw [sz.index]; decide) (by decide) (allowed (x := (.read, p.state + 928, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 928) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .index (d := 8) (w := 4) (by rw [sz.index]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .index (d := 12) (w := 4) (by rw [sz.index]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .index (d := 16) (w := 4) (by rw [sz.index]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .index (d := 20) (w := 4) (by rw [sz.index]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .index (d := 24) (w := 4) (by rw [sz.index]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .index (d := 28) (w := 4) (by rw [sz.index]; decide) (by decide) (allowed (x := (.write, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 104 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 104) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .index (d := 32) (w := 4) (by rw [sz.index]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .index (d := 36) (w := 4) (by rw [sz.index]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem tableLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (tableLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 36) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.state + 928, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 928) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 40) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 44) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 48) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 52) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

end Quic.StreamNew.ARM64
