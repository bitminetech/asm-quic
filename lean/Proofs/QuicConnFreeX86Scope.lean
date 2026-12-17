import Proofs.QuicConnFreeX86Trace
import Proofs.QuicConnFreeRoom

namespace Quic.ConnFree.X86_64

open Quic.Baseline Quic.ConnFree.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event Access inside)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

structure Sizes (profile : Profile) (p : Buffers) : Prop where
  wrapper : (Part.region profile p .wrapper).size = 353
  heap : (Part.region profile p .heap).size = 208
  conn : (Part.region profile p .conn).size = 19
  index : (Part.region profile p .index).size = 23
  slot : (Part.region profile p .slot).size = 24
  stream : (Part.region profile p .stream).size = 296
  stack : stackWritable profile = 256
  caller : profile.stack = 8

theorem sizes (os : OS) (p : Buffers) : Sizes os.profile p := by
  cases os <;> constructor <;> rfl

variable {profile : Profile} {p : Buffers} {l : Layout}

private theorem noneAllowed : ∀ x ∈ ([] : List (Access × Address × Nat)), Permitted profile p x :=
  by simp

private theorem allowed {x : Access × Address × Nat} (ok : Permitted profile p x) :
    ∀ y ∈ [x], Permitted profile p y := by simpa

theorem slotLog_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (slotLog p) := by
  refine Scoped.cons (g.event .slot (d := 0) (w := 3) (by rw [sz.slot]; decide) (by decide) (allowed (x := (.read, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 168 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 168) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .slot (d := 3) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 7) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 11) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 15) (w := 3) (by rw [sz.slot]; decide) (by decide) (allowed (x := (.read, p.state + 928, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 928) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .slot (d := 18) (w := 3) (by rw [sz.slot]; decide) (by decide) (allowed (x := (.write, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 176 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 176) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .slot (d := 21) (w := 2) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 23) (w := 1) (by rw [sz.slot]; decide) (by decide) (allowed (x := (.read, p.sp - 128, 8)) ?_)) ?_
  · have eq : p.sp - 128 = p.stackBase profile + BitVec.ofNat 64 128 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 128) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  exact Scoped.empty

theorem openLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (openLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 0) (w := 1) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 8, 8)) ?_)) ?_
  · have eq : p.sp - 8 = p.stackBase profile + BitVec.ofNat 64 248 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 248) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 1) (w := 1) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 16, 8)) ?_)) ?_
  · have eq : p.sp - 16 = p.stackBase profile + BitVec.ofNat 64 240 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 240) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 2) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 24, 8)) ?_)) ?_
  · have eq : p.sp - 24 = p.stackBase profile + BitVec.ofNat 64 232 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 232) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 4) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 32, 8)) ?_)) ?_
  · have eq : p.sp - 32 = p.stackBase profile + BitVec.ofNat 64 224 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 224) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 6) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 40, 8)) ?_)) ?_
  · have eq : p.sp - 40 = p.stackBase profile + BitVec.ofNat 64 216 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 216) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 8) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 48, 8)) ?_)) ?_
  · have eq : p.sp - 48 = p.stackBase profile + BitVec.ofNat 64 208 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 208) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 10) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 14) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 17) (w := 3) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.offset, 8)) ?_)) ?_
  · exact Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)
  refine Scoped.cons (g.event .wrapper (d := 20) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem ringTest_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (ringTest p l) := by
  refine Scoped.cons (g.event .wrapper (d := 48) (w := 7) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.conn + 2192, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 2192) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 55) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 58) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem historyTest_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {off : Nat} (ok : off + 8 ≤ p.extent) :
    Scoped profile p (historyTest p l off) := by
  refine Scoped.cons (g.event .wrapper (d := 60) (w := 7) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.conn + 2200, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 2200) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 67) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 71) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 74) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p off, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := off) ok (by decide))
  refine Scoped.cons (g.event .wrapper (d := 78) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 81) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem tlsCall_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (tlsCall p l) := by
  refine Scoped.cons (g.event .wrapper (d := 23) (w := 7) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.conn + 2032, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 2032) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 30) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, releaseCell p, 8)) ?_)) ?_
  · have eq : releaseCell p = p.stackBase profile + BitVec.ofNat 64 184 := by
      unfold releaseCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 184) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 35) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 40) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 43) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 128, 8)) ?_)) ?_
  · have eq : p.sp - 128 = p.stackBase profile + BitVec.ofNat 64 128 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 128) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem historyCall_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (historyCall p) := by
  refine Scoped.cons (g.event .wrapper (d := 83) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, releaseCell p, 8)) ?_)) ?_
  · have eq : releaseCell p = p.stackBase profile + BitVec.ofNat 64 184 := by
      unfold releaseCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 184) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 88) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 93) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 96) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 128, 8)) ?_)) ?_
  · have eq : p.sp - 128 = p.stackBase profile + BitVec.ofNat 64 128 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 128) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem ringCall_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (ringCall p) := by
  refine Scoped.cons (g.event .wrapper (d := 101) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 104) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, releaseCell p, 8)) ?_)) ?_
  · have eq : releaseCell p = p.stackBase profile + BitVec.ofNat 64 184 := by
      unfold releaseCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 184) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 109) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 114) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 117) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 128, 8)) ?_)) ?_
  · have eq : p.sp - 128 = p.stackBase profile + BitVec.ofNat 64 128 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 128) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem tokenCall_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (tokenCall p l) := by
  refine Scoped.cons (g.event .wrapper (d := 122) (w := 7) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.conn + 328, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 328) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 129) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, releaseCell p, 8)) ?_)) ?_
  · have eq : releaseCell p = p.stackBase profile + BitVec.ofNat 64 184 := by
      unfold releaseCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 184) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 134) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 139) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 142) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 128, 8)) ?_)) ?_
  · have eq : p.sp - 128 = p.stackBase profile + BitVec.ofNat 64 128 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 128) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem txCall_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < 3) :
    Scoped profile p (txCall p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 160) (w := 7) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p (l.space i) + 368, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.space i)) (d := 368) (w := 8) (by have := room.space i ok; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 167) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, releaseCell p, 8)) ?_)) ?_
  · have eq : releaseCell p = p.stackBase profile + BitVec.ofNat 64 184 := by
      unfold releaseCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 184) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 172) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 177) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 180) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 128, 8)) ?_)) ?_
  · have eq : p.sp - 128 = p.stackBase profile + BitVec.ofNat 64 128 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 128) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem rxCall_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < 3) :
    Scoped profile p (rxCall p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 185) (w := 7) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p (l.space i) + 392, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.space i)) (d := 392) (w := 8) (by have := room.space i ok; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 192) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, releaseCell p, 8)) ?_)) ?_
  · have eq : releaseCell p = p.stackBase profile + BitVec.ofNat 64 184 := by
      unfold releaseCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 184) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 197) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 202) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 205) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 128, 8)) ?_)) ?_
  · have eq : p.sp - 128 = p.stackBase profile + BitVec.ofNat 64 128 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 128) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem spaceStart_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (spaceStart p) := by
  refine Scoped.cons (g.event .wrapper (d := 147) (w := 7) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 154) (w := 6) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem spaceEnd_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < 3) :
    Scoped profile p (spaceEnd p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 210) (w := 11) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p (l.space i) + 368, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.space i)) (d := 368) (w := 8) (by have := room.space i ok; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 221) (w := 11) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p (l.space i) + 392, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.space i)) (d := 392) (w := 8) (by have := room.space i ok; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 232) (w := 7) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 239) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 242) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem readHead_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (readHead p l) := by
  refine Scoped.cons (g.event .wrapper (d := 244) (w := 7) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.conn + 2184, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 2184) (w := 8) (by have := room.connection; omega) (by decide))
  exact Scoped.empty

theorem streamTest_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (streamTest p) := by
  refine Scoped.cons (g.event .wrapper (d := 251) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 255) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem slotCall_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (slotCall p) := by
  refine Scoped.cons (g.event .wrapper (d := 257) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 168 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 168) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 262) (w := 7) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 269) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 274) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 279) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 128, 8)) ?_)) ?_
  · have eq : p.sp - 128 = p.stackBase profile + BitVec.ofNat 64 128 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 128) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem streamCall_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.streams) :
    Scoped profile p (streamCall p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 284) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 176 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 176) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 289) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 293) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p (l.base.slot i) + 24, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 24) (w := 8) (by have := room.slot i ok; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 297) (w := 5) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 302) (w := 3) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 305) (w := 5) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, p.sp - 128, 8)) ?_)) ?_
  · have eq : p.sp - 128 = p.stackBase profile + BitVec.ofNat 64 128 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 128) (w := 8) (by rw [sz.stack]; decide) (by decide))
  exact Scoped.empty

theorem again_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (again p) := by
  refine Scoped.cons (g.event .wrapper (d := 310) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem epilogue_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (epilogue p l) := by
  refine Scoped.cons (g.event .wrapper (d := 312) (w := 2) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 314) (w := 7) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.conn + 2032, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 2032) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 321) (w := 7) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.conn + 2192, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 2192) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 328) (w := 7) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.conn + 328, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 328) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 335) (w := 3) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.conn + 4, 4)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 4) (w := 4) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 338) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 342) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp - 48, 8)) ?_)) ?_
  · have eq : p.sp - 48 = p.stackBase profile + BitVec.ofNat 64 208 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 208) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 344) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp - 40, 8)) ?_)) ?_
  · have eq : p.sp - 40 = p.stackBase profile + BitVec.ofNat 64 216 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 216) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 346) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp - 32, 8)) ?_)) ?_
  · have eq : p.sp - 32 = p.stackBase profile + BitVec.ofNat 64 224 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 224) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 348) (w := 2) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp - 24, 8)) ?_)) ?_
  · have eq : p.sp - 24 = p.stackBase profile + BitVec.ofNat 64 232 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 232) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 350) (w := 1) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp - 16, 8)) ?_)) ?_
  · have eq : p.sp - 16 = p.stackBase profile + BitVec.ofNat 64 240 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 240) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 351) (w := 1) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp - 8, 8)) ?_)) ?_
  · have eq : p.sp - 8 = p.stackBase profile + BitVec.ofNat 64 248 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 248) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 352) (w := 1) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.sp, 8)) ?_)) ?_
  · have eq : p.sp = p.stackBase profile + BitVec.ofNat 64 256 := by
      unfold Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 256) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  exact Scoped.empty

end Quic.ConnFree.X86_64
