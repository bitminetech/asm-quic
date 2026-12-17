import Proofs.QuicStreamFreeARM64Trace
import Proofs.QuicStreamFreeRoom

namespace Quic.StreamFree.ARM64

open Quic.Baseline Quic.StreamFree.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event Access inside)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

structure Sizes (profile : Profile) (p : Buffers) : Prop where
  wrapper : (Part.region profile p .wrapper).size = 296
  heap : (Part.region profile p .heap).size = 240
  conn : (Part.region profile p .conn).size = 32
  index : (Part.region profile p .index).size = 40
  slot : (Part.region profile p .slot).size = 32
  stack : stackWritable profile = 128
  caller : profile.stack = 0

theorem sizes (os : OS) (p : Buffers) : Sizes os.profile p := by
  cases os <;> constructor <;> rfl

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
  refine Scoped.cons (g.event .conn (d := 4) (w := 4) (by rw [sz.conn]; decide) (by decide) (allowed (x := (.read, p.state + 912, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 912) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .conn (d := 8) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 12) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 16) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 20) (w := 4) (by rw [sz.conn]; decide) (by decide) (allowed (x := (.write, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 104 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 104) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .conn (d := 24) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 28) (w := 4) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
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

theorem slotLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (slotLog p) := by
  refine Scoped.cons (g.event .slot (d := 0) (w := 4) (by rw [sz.slot]; decide) (by decide) (allowed (x := (.read, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 96 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 96) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .slot (d := 4) (w := 4) (by rw [sz.slot]; decide) (by decide) (allowed (x := (.read, p.state + 928, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 928) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .slot (d := 8) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 12) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 16) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 20) (w := 4) (by rw [sz.slot]; decide) (by decide) (allowed (x := (.write, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 104 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 104) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .slot (d := 24) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 28) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem openLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (openLog p) := by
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
  refine Scoped.cons (g.event .wrapper (d := 28) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 32) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.offset, 8)) ?_)) ?_
  · exact Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)
  refine Scoped.cons (g.event .wrapper (d := 36) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 40) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 44) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 48) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 52) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem enteredLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (enteredLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 56) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 104 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 104) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 60) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 64) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem sendTest_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (sendTest p l) := by
  refine Scoped.cons (g.event .wrapper (d := 68) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.stream + 72, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 72) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 72) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem sendRelease_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {off : Nat} (ok : off + 8 ≤ p.extent) :
    Scoped profile p (sendRelease p l off) := by
  refine Scoped.cons (g.event .wrapper (d := 76) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 80) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p off, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := off) ok (by decide))
  refine Scoped.cons (g.event .wrapper (d := 84) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.stream + 72, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 72) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 88) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, releaseCell p, 8)) ?_)) ?_
  · have eq : releaseCell p = p.stackBase profile + BitVec.ofNat 64 112 := by
      unfold releaseCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 112) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 92) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 96) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 100) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem sendBack_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (sendBack p) := by
  refine Scoped.cons (g.event .wrapper (d := 104) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem receiveTest_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (receiveTest p l) := by
  refine Scoped.cons (g.event .wrapper (d := 108) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.stream + 304, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 304) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 112) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem receiveRelease_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {off : Nat} (ok : off + 8 ≤ p.extent) :
    Scoped profile p (receiveRelease p l off) := by
  refine Scoped.cons (g.event .wrapper (d := 116) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 120) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p off, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := off) ok (by decide))
  refine Scoped.cons (g.event .wrapper (d := 124) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.stream + 304, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 304) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 128) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, releaseCell p, 8)) ?_)) ?_
  · have eq : releaseCell p = p.stackBase profile + BitVec.ofNat 64 112 := by
      unfold releaseCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 112) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 132) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 136) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 140) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem receiveBack_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (receiveBack p) := by
  refine Scoped.cons (g.event .wrapper (d := 144) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem reverseLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (reverseLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 148) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 152) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 96 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 96) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 156) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 160) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 164) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 168) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem compareLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (compareLog p l) := by
  refine Scoped.cons (g.event .wrapper (d := 172) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 104 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 104) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 176) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.conn + 2184, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 2184) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 180) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 184) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem replaceHead_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (replaceHead p l) := by
  refine Scoped.cons (g.event .wrapper (d := 188) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.stream + 24, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 24) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 192) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.conn + 2184, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 2184) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 196) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem seekLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (seekLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 200) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 204) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 208) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 212) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 96 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 96) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 216) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 220) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 224) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 228) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem nextLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.streams) :
    Scoped profile p (nextLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 232) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 104 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 104) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 236) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 240) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p (l.slot i) + 24, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.slot i)) (d := 24) (w := 8) (by have := room.slot i ok; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 244) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 248) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem replaceNext_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.streams) :
    Scoped profile p (replaceNext p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 252) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.stream + 24, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 24) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 256) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p (l.slot i) + 24, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.slot i)) (d := 24) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem epilogue_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (epilogue p l) := by
  refine Scoped.cons (g.event .wrapper (d := 260) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.stream + 4, 4)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 4) (w := 4) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 264) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 268) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 80, 16)) ?_)) ?_
  · have eq : frameBase p + 80 = p.stackBase profile + BitVec.ofNat 64 80 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 80) (w := 16) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 272) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 64, 16)) ?_)) ?_
  · have eq : frameBase p + 64 = p.stackBase profile + BitVec.ofNat 64 64 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 64) (w := 16) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 276) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 48, 16)) ?_)) ?_
  · have eq : frameBase p + 48 = p.stackBase profile + BitVec.ofNat 64 48 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 48) (w := 16) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 280) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 32, 16)) ?_)) ?_
  · have eq : frameBase p + 32 = p.stackBase profile + BitVec.ofNat 64 32 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 32) (w := 16) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 284) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 16, 16)) ?_)) ?_
  · have eq : frameBase p + 16 = p.stackBase profile + BitVec.ofNat 64 16 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 16) (w := 16) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 288) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 0, 16)) ?_)) ?_
  · have eq : frameBase p + 0 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 0) (w := 16) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 292) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

end Quic.StreamFree.ARM64
