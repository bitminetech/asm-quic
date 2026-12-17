import Proofs.QuicStreamFreeX86Trace
import Proofs.QuicStreamFreeRoom

namespace Quic.StreamFree.X86_64

open Quic.Baseline Quic.StreamFree.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event Access inside)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

structure Sizes (profile : Profile) (p : Buffers) : Prop where
  wrapper : (Part.region profile p .wrapper).size = 296
  heap : (Part.region profile p .heap).size = 208
  conn : (Part.region profile p .conn).size = 19
  index : (Part.region profile p .index).size = 23
  slot : (Part.region profile p .slot).size = 24
  stack : stackWritable profile = 128
  caller : profile.stack = 8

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
  refine Scoped.cons (g.event .conn (d := 0) (w := 3) (by rw [sz.conn]; decide) (by decide) (allowed (x := (.read, stateAt p l.stream + 8, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 8) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .conn (d := 3) (w := 7) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 10) (w := 3) (by rw [sz.conn]; decide) (by decide) (allowed (x := (.read, p.state + 912, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 912) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .conn (d := 13) (w := 3) (by rw [sz.conn]; decide) (by decide) (allowed (x := (.write, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 48 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 48) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .conn (d := 16) (w := 2) (by rw [sz.conn]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .conn (d := 18) (w := 1) (by rw [sz.conn]; decide) (by decide) (allowed (x := (.read, p.sp - 128, 8)) ?_)) ?_
  · have eq : p.sp - 128 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 0) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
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
  refine Scoped.cons (g.event .index (d := 22) (w := 1) (by rw [sz.index]; decide) (by decide) (allowed (x := (.read, p.sp - 128, 8)) ?_)) ?_
  · have eq : p.sp - 128 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 0) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  exact Scoped.empty

theorem slotLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (slotLog p) := by
  refine Scoped.cons (g.event .slot (d := 0) (w := 3) (by rw [sz.slot]; decide) (by decide) (allowed (x := (.read, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 40 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 40) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .slot (d := 3) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 7) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 11) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 15) (w := 3) (by rw [sz.slot]; decide) (by decide) (allowed (x := (.read, p.state + 928, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 928) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .slot (d := 18) (w := 3) (by rw [sz.slot]; decide) (by decide) (allowed (x := (.write, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 48 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 48) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .slot (d := 21) (w := 2) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 23) (w := 1) (by rw [sz.slot]; decide) (by decide) (allowed (x := (.read, p.sp - 128, 8)) ?_)) ?_
  · have eq : p.sp - 128 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 0) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  exact Scoped.empty

theorem openLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (openLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 0) (w := 1) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 8, 8)) ?_)) ?_
  · have eq : p.sp - 8 = p.stackBase profile + BitVec.ofNat 64 120 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 120) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 1) (w := 1) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 16, 8)) ?_)) ?_
  · have eq : p.sp - 16 = p.stackBase profile + BitVec.ofNat 64 112 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 112) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 2) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 24, 8)) ?_)) ?_
  · have eq : p.sp - 24 = p.stackBase profile + BitVec.ofNat 64 104 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 104) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 4) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 32, 8)) ?_)) ?_
  · have eq : p.sp - 32 = p.stackBase profile + BitVec.ofNat 64 96 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 96) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 6) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 40, 8)) ?_)) ?_
  · have eq : p.sp - 40 = p.stackBase profile + BitVec.ofNat 64 88 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 88) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 8) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 48, 8)) ?_)) ?_
  · have eq : p.sp - 48 = p.stackBase profile + BitVec.ofNat 64 80 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 80) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 10) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 14) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 17) (w := 3) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.offset, 8)) ?_)) ?_
  · exact Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)
  refine Scoped.cons (g.event .wrapper (d := 20) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 24) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 27) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 31) (w := 7) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 38) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 43) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 128, 8)) ?_)) ?_
  · have eq : p.sp - 128 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 0) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem enteredLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (enteredLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 48) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 48 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 48) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 53) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 57) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem sendTest_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (sendTest p l) := by
  refine Scoped.cons (g.event .wrapper (d := 60) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.stream + 72, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 72) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 64) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 67) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem sendRelease_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {off : Nat} (ok : off + 8 ≤ p.extent) :
    Scoped profile p (sendRelease p l off) := by
  refine Scoped.cons (g.event .wrapper (d := 69) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p off, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := off) ok (by decide))
  refine Scoped.cons (g.event .wrapper (d := 73) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.stream + 72, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 72) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 77) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, releaseCell p, 8)) ?_)) ?_
  · have eq : releaseCell p = p.stackBase profile + BitVec.ofNat 64 56 := by
      unfold releaseCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 56) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 82) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 87) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 90) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 128, 8)) ?_)) ?_
  · have eq : p.sp - 128 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 0) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem sendBack_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (sendBack p) := by
  refine Scoped.cons (g.event .wrapper (d := 95) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem receiveTest_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (receiveTest p l) := by
  refine Scoped.cons (g.event .wrapper (d := 97) (w := 7) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.stream + 304, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 304) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 104) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 107) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem receiveRelease_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {off : Nat} (ok : off + 8 ≤ p.extent) :
    Scoped profile p (receiveRelease p l off) := by
  refine Scoped.cons (g.event .wrapper (d := 109) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p off, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := off) ok (by decide))
  refine Scoped.cons (g.event .wrapper (d := 113) (w := 7) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.stream + 304, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 304) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 120) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, releaseCell p, 8)) ?_)) ?_
  · have eq : releaseCell p = p.stackBase profile + BitVec.ofNat 64 56 := by
      unfold releaseCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 56) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 125) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 130) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 133) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 128, 8)) ?_)) ?_
  · have eq : p.sp - 128 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 0) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem receiveBack_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (receiveBack p) := by
  refine Scoped.cons (g.event .wrapper (d := 138) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem reverseLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (reverseLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 140) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 143) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 146) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 40 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 40) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 151) (w := 7) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 158) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 163) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 168) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 128, 8)) ?_)) ?_
  · have eq : p.sp - 128 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 0) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem compareLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (compareLog p l) := by
  refine Scoped.cons (g.event .wrapper (d := 173) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 48 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 48) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 178) (w := 8) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.conn + 2184, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 2184) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 186) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 189) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem replaceHead_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (replaceHead p l) := by
  refine Scoped.cons (g.event .wrapper (d := 191) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.stream + 24, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 24) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 195) (w := 8) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.conn + 2184, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 2184) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 203) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem seekLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (seekLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 205) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 209) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 211) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 214) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 40 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 40) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 219) (w := 7) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 226) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 231) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 236) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 128, 8)) ?_)) ?_
  · have eq : p.sp - 128 = p.stackBase profile + BitVec.ofNat 64 0 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 0) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem nextLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.streams) :
    Scoped profile p (nextLog p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 241) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 48 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 48) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 246) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 250) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p (l.slot i) + 24, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.slot i)) (d := 24) (w := 8) (by have := room.slot i ok; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 254) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 257) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem replaceNext_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.streams) :
    Scoped profile p (replaceNext p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 264) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.stream + 24, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 24) (w := 8) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 268) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p (l.slot i) + 24, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.slot i)) (d := 24) (w := 8) (by have := room.slot i ok; omega) (by decide))
  exact Scoped.empty

theorem retryLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (retryLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 259) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 262) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem epilogue_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (epilogue p l) := by
  refine Scoped.cons (g.event .wrapper (d := 272) (w := 7) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.stream + 4, 4)) ?_)) ?_
  · exact Or.inl (g.field (off := l.stream) (d := 4) (w := 4) (by have := room.stream; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 279) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 281) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 285) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp - 48, 8)) ?_)) ?_
  · have eq : p.sp - 48 = p.stackBase profile + BitVec.ofNat 64 80 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 80) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 287) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp - 40, 8)) ?_)) ?_
  · have eq : p.sp - 40 = p.stackBase profile + BitVec.ofNat 64 88 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 88) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 289) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp - 32, 8)) ?_)) ?_
  · have eq : p.sp - 32 = p.stackBase profile + BitVec.ofNat 64 96 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 96) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 291) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp - 24, 8)) ?_)) ?_
  · have eq : p.sp - 24 = p.stackBase profile + BitVec.ofNat 64 104 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 104) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 293) (w := 1) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp - 16, 8)) ?_)) ?_
  · have eq : p.sp - 16 = p.stackBase profile + BitVec.ofNat 64 112 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 112) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 294) (w := 1) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp - 8, 8)) ?_)) ?_
  · have eq : p.sp - 8 = p.stackBase profile + BitVec.ofNat 64 120 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 120) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 295) (w := 1) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp, 8)) ?_)) ?_
  · have eq : p.sp = p.stackBase profile + BitVec.ofNat 64 128 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 128) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  exact Scoped.empty

end Quic.StreamFree.X86_64
