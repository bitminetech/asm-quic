import Proofs.QuicStreamFreeRISCV64Trace
import Proofs.QuicStreamFreeRoom

namespace Quic.StreamFree.RISCV64

open Quic.Baseline Quic.StreamFree.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event Access inside)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

structure Sizes (profile : Profile) (p : Buffers) : Prop where
  wrapper : (Part.region profile p .wrapper).size = 240
  heap : (Part.region profile p .heap).size = 196
  conn : (Part.region profile p .conn).size = 24
  index : (Part.region profile p .index).size = 28
  slot : (Part.region profile p .slot).size = 20
  stack : stackWritable profile = 144
  caller : profile.stack = 0

theorem sizes (p : Buffers) : Sizes .linuxRV p := by
  constructor <;> rfl

variable {profile : Profile} {p : Buffers} {l : Layout}

private theorem noneAllowed : ∀ x ∈ ([] : List (Access × Address × Nat)), Permitted profile p x :=
  by simp

private theorem allowed {x : Access × Address × Nat} (ok : Permitted profile p x) :
    ∀ y ∈ [x], Permitted profile p y := by simpa

theorem connLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (connLog p l) := by
  refine Scoped.cons (g.event .conn (d := 0) (w := 4) (by rw [sz.conn]; decide) (by decide) (allowed (x := (.read, stateAt p l.stream + 8, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 8) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .conn (d := 2) (w := 2) (by rw [sz.conn]; decide) (by decide) (allowed (x := (.read, p.state + 912, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 912) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .conn (d := 4) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 8) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 12) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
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

theorem slotLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (slotLog p) := by
  refine Scoped.cons (g.event .slot (d := 0) (w := 4) (by rw [sz.slot]; decide) (by decide) (allowed (x := (.read, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 112 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 112) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .slot (d := 2) (w := 2) (by rw [sz.slot]; decide) (by decide) (allowed (x := (.read, p.state + 928, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 928) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .slot (d := 4) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 8) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 12) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 14) (w := 2) (by rw [sz.slot]; decide) (by decide) (allowed (x := (.write, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 120 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 120) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .slot (d := 16) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 18) (w := 2) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem openLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (openLog p) := by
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
  refine Scoped.cons (g.event .wrapper (d := 28) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 30) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.offset, 8)) ?_)) ?_
  · exact Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)
  refine Scoped.cons (g.event .wrapper (d := 32) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 34) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 36) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 38) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 42) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 44) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem enteredLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (enteredLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 48) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 120 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 120) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 50) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 52) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem sendTest_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (sendTest p l) := by
  refine Scoped.cons (g.event .wrapper (d := 54) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.stream + 72, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 72) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 58) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem sendRelease_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {off : Nat} (ok : off + 8 ≤ p.extent) :
    Scoped profile p (sendRelease p l off) := by
  refine Scoped.cons (g.event .wrapper (d := 60) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 64) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p off, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := off) ok (by decide))
  refine Scoped.cons (g.event .wrapper (d := 68) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.stream + 72, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 72) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 72) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, releaseCell p, 8)) ?_)) ?_
  · have eq : releaseCell p = p.stackBase profile + BitVec.ofNat 64 128 := by
      unfold releaseCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 128) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 74) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 76) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 78) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem sendBack_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (sendBack p) := by
  refine Scoped.cons (g.event .wrapper (d := 82) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem receiveTest_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (receiveTest p l) := by
  refine Scoped.cons (g.event .wrapper (d := 84) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.stream + 304, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 304) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 88) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem receiveRelease_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {off : Nat} (ok : off + 8 ≤ p.extent) :
    Scoped profile p (receiveRelease p l off) := by
  refine Scoped.cons (g.event .wrapper (d := 90) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 94) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p off, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := off) ok (by decide))
  refine Scoped.cons (g.event .wrapper (d := 98) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.stream + 304, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 304) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 102) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, releaseCell p, 8)) ?_)) ?_
  · have eq : releaseCell p = p.stackBase profile + BitVec.ofNat 64 128 := by
      unfold releaseCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 128) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 104) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 106) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 108) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem receiveBack_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (receiveBack p) := by
  refine Scoped.cons (g.event .wrapper (d := 112) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem reverseLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (reverseLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 114) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 118) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 112 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 112) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 120) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 124) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 126) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 128) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem compareLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (compareLog p l) := by
  refine Scoped.cons (g.event .wrapper (d := 132) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 120 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 120) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 134) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 138) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.conn + 2184, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 2184) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 142) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem replaceHead_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (replaceHead p l) := by
  refine Scoped.cons (g.event .wrapper (d := 146) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.stream + 24, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 24) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 150) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 154) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.conn + 2184, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 2184) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 158) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem seekLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (seekLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 160) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 162) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 166) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 168) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 112 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 112) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 170) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 174) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 176) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 178) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem nextLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.streams) :
    Scoped profile p (nextLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 182) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 120 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 120) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 184) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 186) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p (l.slot i) + 24, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.slot i)) (d := 24) (w := 8) (by have := room.slot i ok; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 190) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem replaceNext_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.streams) :
    Scoped profile p (replaceNext p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 194) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.stream + 24, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 24) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 198) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p (l.slot i) + 24, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.slot i)) (d := 24) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem epilogue_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (epilogue p l) := by
  refine Scoped.cons (g.event .wrapper (d := 202) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.stream + 4, 4)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 4) (w := 4) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 206) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 208) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 0, 8)) ?_)) ?_
  · have eq : frameBase p + 0 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 0) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 210) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 8, 8)) ?_)) ?_
  · have eq : frameBase p + 8 = p.stackBase profile + BitVec.ofNat 64 8 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 8) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 212) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 16, 8)) ?_)) ?_
  · have eq : frameBase p + 16 = p.stackBase profile + BitVec.ofNat 64 16 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 16) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 214) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 24, 8)) ?_)) ?_
  · have eq : frameBase p + 24 = p.stackBase profile + BitVec.ofNat 64 24 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 24) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 216) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 32, 8)) ?_)) ?_
  · have eq : frameBase p + 32 = p.stackBase profile + BitVec.ofNat 64 32 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 32) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 218) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 40, 8)) ?_)) ?_
  · have eq : frameBase p + 40 = p.stackBase profile + BitVec.ofNat 64 40 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 40) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 220) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 48, 8)) ?_)) ?_
  · have eq : frameBase p + 48 = p.stackBase profile + BitVec.ofNat 64 48 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 48) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 222) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 56, 8)) ?_)) ?_
  · have eq : frameBase p + 56 = p.stackBase profile + BitVec.ofNat 64 56 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 56) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 224) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 64, 8)) ?_)) ?_
  · have eq : frameBase p + 64 = p.stackBase profile + BitVec.ofNat 64 64 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 64) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 226) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 72, 8)) ?_)) ?_
  · have eq : frameBase p + 72 = p.stackBase profile + BitVec.ofNat 64 72 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 72) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 228) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 80, 8)) ?_)) ?_
  · have eq : frameBase p + 80 = p.stackBase profile + BitVec.ofNat 64 80 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 80) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 230) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 88, 8)) ?_)) ?_
  · have eq : frameBase p + 88 = p.stackBase profile + BitVec.ofNat 64 88 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 88) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 232) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 96, 8)) ?_)) ?_
  · have eq : frameBase p + 96 = p.stackBase profile + BitVec.ofNat 64 96 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 96) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 234) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 236) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

end Quic.StreamFree.RISCV64
