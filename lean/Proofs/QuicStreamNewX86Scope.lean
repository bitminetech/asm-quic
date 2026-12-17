import Proofs.QuicStreamNewX86Finish

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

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
  refine Scoped.cons (g.event .wrapper (d := 49) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 54) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 59) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p - 8, 8)) ?_)) ?_
  · have eq : frameBase p - 8 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 0) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem branchLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (branchLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 64) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 66) (w := 6) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem creditLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) (pending : Bool) :
    Scoped profile p (creditLog p l i pending) := by
  refine Scoped.cons (g.event .wrapper (d := 144) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 146) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 150) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 153) (w := 8) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, ptr p (l.base.conn + (if pending then 2072 else 2064)), 8)) ?_)) ?_
  · exact Or.inl (g.state (off := l.base.conn + (if pending then 2072 else 2064)) (w := 8) (by have := room.connection; split <;> omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 161) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 120, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 120) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem flagsLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (flagsLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 165) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 168) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 48, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 48) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem connLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (connLog p) := by
  refine Scoped.cons (g.event .conn (d := 0) (w := 3) (by rw [sz.conn]; decide) (by decide) (allowed (x := (.read, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 40 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 40) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .conn (d := 3) (w := 3) (by rw [sz.conn]; decide) (by decide) (allowed (x := (.read, p.state + 912, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 912) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .conn (d := 6) (w := 7) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 13) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 17) (w := 3) (by rw [sz.conn]; decide) (by decide) (allowed (x := (.write, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 48 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 48) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .conn (d := 20) (w := 2) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 22) (w := 1) (by rw [sz.conn]; decide) (by decide) (allowed (x := (.read, p.sp - 112, 8)) ?_)) ?_
  · have eq : p.sp - 112 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 0) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  exact Scoped.empty

theorem connectLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (connectLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 10) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 14) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 17) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem pushLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (pushLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 0) (w := 1) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 8, 8)) ?_)) ?_
  · have eq : p.sp - 8 = p.stackBase profile + BitVec.ofNat 64 104 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 104) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 1) (w := 1) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 16, 8)) ?_)) ?_
  · have eq : p.sp - 16 = p.stackBase profile + BitVec.ofNat 64 96 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 96) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 2) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 24, 8)) ?_)) ?_
  · have eq : p.sp - 24 = p.stackBase profile + BitVec.ofNat 64 88 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 88) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 4) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 32, 8)) ?_)) ?_
  · have eq : p.sp - 32 = p.stackBase profile + BitVec.ofNat 64 80 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 80) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 6) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 40, 8)) ?_)) ?_
  · have eq : p.sp - 40 = p.stackBase profile + BitVec.ofNat 64 72 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 72) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 8) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 48, 8)) ?_)) ?_
  · have eq : p.sp - 48 = p.stackBase profile + BitVec.ofNat 64 64 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 64) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem exitLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (exitLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 255) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 259) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp - 48, 8)) ?_)) ?_
  · have eq : p.sp - 48 = p.stackBase profile + BitVec.ofNat 64 64 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 64) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 261) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp - 40, 8)) ?_)) ?_
  · have eq : p.sp - 40 = p.stackBase profile + BitVec.ofNat 64 72 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 72) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 263) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp - 32, 8)) ?_)) ?_
  · have eq : p.sp - 32 = p.stackBase profile + BitVec.ofNat 64 80 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 80) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 265) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp - 24, 8)) ?_)) ?_
  · have eq : p.sp - 24 = p.stackBase profile + BitVec.ofNat 64 88 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 88) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 267) (w := 1) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp - 16, 8)) ?_)) ?_
  · have eq : p.sp - 16 = p.stackBase profile + BitVec.ofNat 64 96 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 96) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 268) (w := 1) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp - 8, 8)) ?_)) ?_
  · have eq : p.sp - 8 = p.stackBase profile + BitVec.ofNat 64 104 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 104) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 269) (w := 1) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp, 8)) ?_)) ?_
  · have eq : p.sp = p.stackBase profile + BitVec.ofNat 64 112 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 112) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  exact Scoped.empty

theorem successLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (successLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 253) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem identityLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (identityLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 128) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.offset + 8, 8)) ?_)) ?_
  · have eq : (p.offset + 8).toNat = p.offset.toNat + 8 :=
      Quic.HeapAlloc.Registered.offset_nat g.offsetValid (d := 8) (w := 8)
        (by change 8 + 8 ≤ 24; decide) (by decide)
    apply Or.inr; apply Or.inl
    unfold inside Buffers.offsetRegion
    simp only [eq]
    omega
  refine Scoped.cons (g.event .wrapper (d := 132) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 32, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 32) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem tagLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (tagLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 136) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.offset + 16, 8)) ?_)) ?_
  · have eq : (p.offset + 16).toNat = p.offset.toNat + 16 :=
      Quic.HeapAlloc.Registered.offset_nat g.offsetValid (d := 16) (w := 8)
        (by change 16 + 8 ≤ 24; decide) (by decide)
    apply Or.inr; apply Or.inl
    unfold inside Buffers.offsetRegion
    simp only [eq]
    omega
  refine Scoped.cons (g.event .wrapper (d := 140) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 40, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 40) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem finalSizeLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (finalSizeLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 172) (w := 11) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 328, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 328) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem receiveLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (receiveLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 183) (w := 7) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.state + 128, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 128) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 190) (w := 7) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 336, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 336) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem pointerLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (pointerLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 72) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 75) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 48 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 48) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 80) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 83) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem ownerLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (ownerLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 113) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 48 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 48) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 118) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 8, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 8) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem generationLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (generationLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 122) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, ptr p l.base.conn, 4)) ?_)) ?_
  · exact Or.inl (g.state (off := l.base.conn) (w := 4) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 124) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 16, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 16) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem connStageLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (connStageLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 86) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 40 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 40) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem indexStageLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (indexStageLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 214) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 40 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 40) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem priorLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.count) :
    Scoped profile p (priorLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 197) (w := 7) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, ptr p l.base.conn + 2184, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.base.conn) (d := 2184) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 204) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p (l.base.slot i) + 24, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 24) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem relativeLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (relativeLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 208) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 211) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem publishLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (publishLog p l) := by
  refine Scoped.cons (g.event .wrapper (d := 241) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 48 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 48) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 246) (w := 7) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, ptr p l.base.conn + 2184, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.base.conn) (d := 2184) (w := 8) (by have := room.connection; omega) (by decide))
  exact Scoped.empty

theorem connCall_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (connCall p) := by
  refine Scoped.cons (g.event .wrapper (d := 91) (w := 7) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 98) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 103) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 108) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 112, 8)) ?_)) ?_
  · have eq : p.sp - 112 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 0) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem indexCall_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (indexCall p) := by
  refine Scoped.cons (g.event .wrapper (d := 219) (w := 7) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 226) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 231) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 236) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 112, 8)) ?_)) ?_
  · have eq : p.sp - 112 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 0) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem strideLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (strideLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 40) (w := 9) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 40 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 40) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem indexLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (indexLog p) := by
  refine Scoped.cons (g.event .index (d := 0) (w := 3) (by rw [sz.index]; decide) (by decide) (allowed (x := (.read, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 40 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 40) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .index (d := 3) (w := 3) (by rw [sz.index]; decide) (by decide) (allowed (x := (.read, p.state + 928, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 928) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .index (d := 6) (w := 7) (by rw [sz.index]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .index (d := 13) (w := 4) (by rw [sz.index]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .index (d := 17) (w := 3) (by rw [sz.index]; decide) (by decide) (allowed (x := (.write, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 48 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 48) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .index (d := 20) (w := 2) (by rw [sz.index]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .index (d := 22) (w := 1) (by rw [sz.index]; decide) (by decide) (allowed (x := (.read, p.sp - 112, 8)) ?_)) ?_
  · have eq : p.sp - 112 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 0) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  exact Scoped.empty

theorem tableLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (tableLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 20) (w := 3) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.offset, 8)) ?_)) ?_
  · exact Or.inr (Or.inl ⟨Nat.le_refl _, by change p.offset.toNat + 8 ≤ p.offset.toNat + 24; omega⟩)
  refine Scoped.cons (g.event .wrapper (d := 23) (w := 7) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.state + 928, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 928) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 30) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 33) (w := 7) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

end Quic.StreamNew.X86_64
