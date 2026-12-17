import Proofs.QuicConnFreeARM64Trace
import Proofs.QuicConnFreeRoom

namespace Quic.ConnFree.ARM64

open Quic.Baseline Quic.ConnFree.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event Access inside)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

structure Sizes (profile : Profile) (p : Buffers) : Prop where
  wrapper : (Part.region profile p .wrapper).size = 320
  heap : (Part.region profile p .heap).size = 240
  conn : (Part.region profile p .conn).size = 32
  index : (Part.region profile p .index).size = 40
  slot : (Part.region profile p .slot).size = 32
  stream : (Part.region profile p .stream).size = 296
  stack : stackWritable profile = 256
  caller : profile.stack = 0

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
  refine Scoped.cons (g.event .slot (d := 0) (w := 4) (by rw [sz.slot]; decide) (by decide) (allowed (x := (.read, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 224 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 224) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .slot (d := 4) (w := 4) (by rw [sz.slot]; decide) (by decide) (allowed (x := (.read, p.state + 928, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := 928) (w := 8) (by have := room.metadata; omega) (by decide))
  refine Scoped.cons (g.event .slot (d := 8) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 12) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 16) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 20) (w := 4) (by rw [sz.slot]; decide) (by decide) (allowed (x := (.write, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 232 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 232) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .slot (d := 24) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .slot (d := 28) (w := 4) (by rw [sz.slot]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem openLog_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (openLog p) := by
  refine Scoped.cons (g.event .wrapper (d := 0) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 0, 16)) ?_)) ?_
  · have eq : frameBase p + 0 = p.stackBase profile + BitVec.ofNat 64 128 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 128) (w := 16) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 4) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 8) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 16, 16)) ?_)) ?_
  · have eq : frameBase p + 16 = p.stackBase profile + BitVec.ofNat 64 144 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 144) (w := 16) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 12) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 32, 16)) ?_)) ?_
  · have eq : frameBase p + 32 = p.stackBase profile + BitVec.ofNat 64 160 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 160) (w := 16) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 16) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 48, 16)) ?_)) ?_
  · have eq : frameBase p + 48 = p.stackBase profile + BitVec.ofNat 64 176 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 176) (w := 16) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 20) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 64, 16)) ?_)) ?_
  · have eq : frameBase p + 64 = p.stackBase profile + BitVec.ofNat 64 192 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 192) (w := 16) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 24) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, frameBase p + 80, 16)) ?_)) ?_
  · have eq : frameBase p + 80 = p.stackBase profile + BitVec.ofNat 64 208 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 208) (w := 16) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 28) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 32) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, p.offset, 8)) ?_)) ?_
  · exact Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)
  refine Scoped.cons (g.event .wrapper (d := 36) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem ringTest_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (ringTest p l) := by
  refine Scoped.cons (g.event .wrapper (d := 60) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.conn + 2192, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 2192) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 64) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem historyTest_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {off : Nat} (ok : off + 8 ≤ p.extent) :
    Scoped profile p (historyTest p l off) := by
  refine Scoped.cons (g.event .wrapper (d := 68) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.conn + 2200, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 2200) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 72) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 76) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 80) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p off, 8)) ?_)) ?_
  · exact Or.inl (g.state (off := off) ok (by decide))
  refine Scoped.cons (g.event .wrapper (d := 84) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem tlsCall_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (tlsCall p l) := by
  refine Scoped.cons (g.event .wrapper (d := 40) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.conn + 2032, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 2032) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 44) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, releaseCell p, 8)) ?_)) ?_
  · have eq : releaseCell p = p.stackBase profile + BitVec.ofNat 64 240 := by
      unfold releaseCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 240) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 48) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 52) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 56) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem historyCall_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (historyCall p) := by
  refine Scoped.cons (g.event .wrapper (d := 88) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, releaseCell p, 8)) ?_)) ?_
  · have eq : releaseCell p = p.stackBase profile + BitVec.ofNat 64 240 := by
      unfold releaseCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 240) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 92) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 96) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 100) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem ringCall_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (ringCall p) := by
  refine Scoped.cons (g.event .wrapper (d := 104) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 108) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, releaseCell p, 8)) ?_)) ?_
  · have eq : releaseCell p = p.stackBase profile + BitVec.ofNat 64 240 := by
      unfold releaseCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 240) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 112) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 116) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 120) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem tokenCall_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (tokenCall p l) := by
  refine Scoped.cons (g.event .wrapper (d := 124) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.conn + 328, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 328) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 128) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, releaseCell p, 8)) ?_)) ?_
  · have eq : releaseCell p = p.stackBase profile + BitVec.ofNat 64 240 := by
      unfold releaseCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 240) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 132) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 136) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 140) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem txCall_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < 3) :
    Scoped profile p (txCall p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 152) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p (l.space i) + 368, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.space i)) (d := 368) (w := 8) (by have := room.space i ok; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 156) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, releaseCell p, 8)) ?_)) ?_
  · have eq : releaseCell p = p.stackBase profile + BitVec.ofNat 64 240 := by
      unfold releaseCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 240) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 160) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 164) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 168) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem rxCall_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < 3) :
    Scoped profile p (rxCall p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 172) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p (l.space i) + 392, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.space i)) (d := 392) (w := 8) (by have := room.space i ok; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 176) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, releaseCell p, 8)) ?_)) ?_
  · have eq : releaseCell p = p.stackBase profile + BitVec.ofNat 64 240 := by
      unfold releaseCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 240) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 180) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 184) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 188) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem spaceStart_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (spaceStart p) := by
  refine Scoped.cons (g.event .wrapper (d := 144) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 148) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem spaceEnd_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < 3) :
    Scoped profile p (spaceEnd p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 192) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p (l.space i) + 368, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.space i)) (d := 368) (w := 8) (by have := room.space i ok; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 196) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p (l.space i) + 392, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.space i)) (d := 392) (w := 8) (by have := room.space i ok; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 200) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 204) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 208) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem readHead_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (readHead p l) := by
  refine Scoped.cons (g.event .wrapper (d := 212) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p l.conn + 2184, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 2184) (w := 8) (by have := room.connection; omega) (by decide))
  exact Scoped.empty

theorem streamTest_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (streamTest p) := by
  refine Scoped.cons (g.event .wrapper (d := 216) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 220) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem slotCall_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (slotCall p) := by
  refine Scoped.cons (g.event .wrapper (d := 224) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, inputCell p, 8)) ?_)) ?_
  · have eq : inputCell p = p.stackBase profile + BitVec.ofNat 64 224 := by
      unfold inputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (g.frameWrite (d := 224) (w := 8) (by rw [sz.stack]; decide) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 228) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 232) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 236) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 240) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem streamCall_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) {i : Nat} (ok : i < l.streams) :
    Scoped profile p (streamCall p l i) := by
  refine Scoped.cons (g.event .wrapper (d := 244) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, outputCell p, 8)) ?_)) ?_
  · have eq : outputCell p = p.stackBase profile + BitVec.ofNat 64 232 := by
      unfold outputCell frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 232) (w := 8) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 248) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 252) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, stateAt p (l.base.slot i) + 24, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := (l.base.slot i)) (d := 24) (w := 8) (by have := room.slot i ok; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 256) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 260) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 264) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem again_scope (g : Geometry profile p) (sz : Sizes profile p) :
    Scoped profile p (again p) := by
  refine Scoped.cons (g.event .wrapper (d := 268) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

theorem epilogue_scope (g : Geometry profile p) (sz : Sizes profile p)
    (room : Room p l) :
    Scoped profile p (epilogue p l) := by
  refine Scoped.cons (g.event .wrapper (d := 272) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.conn + 2032, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 2032) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 276) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.conn + 2192, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 2192) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 280) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.conn + 328, 8)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 328) (w := 8) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 284) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.write, stateAt p l.conn + 4, 4)) ?_)) ?_
  · exact Or.inl (g.field (off := l.conn) (d := 4) (w := 4) (by have := room.connection; omega) (by decide))
  refine Scoped.cons (g.event .wrapper (d := 288) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  refine Scoped.cons (g.event .wrapper (d := 292) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 80, 16)) ?_)) ?_
  · have eq : frameBase p + 80 = p.stackBase profile + BitVec.ofNat 64 208 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 208) (w := 16) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 296) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 64, 16)) ?_)) ?_
  · have eq : frameBase p + 64 = p.stackBase profile + BitVec.ofNat 64 192 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 192) (w := 16) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 300) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 48, 16)) ?_)) ?_
  · have eq : frameBase p + 48 = p.stackBase profile + BitVec.ofNat 64 176 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 176) (w := 16) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 304) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 32, 16)) ?_)) ?_
  · have eq : frameBase p + 32 = p.stackBase profile + BitVec.ofNat 64 160 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 160) (w := 16) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 308) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 16, 16)) ?_)) ?_
  · have eq : frameBase p + 16 = p.stackBase profile + BitVec.ofNat 64 144 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 144) (w := 16) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 312) (w := 4) (by rw [sz.wrapper]; decide) (by decide) (allowed (x := (.read, frameBase p + 0, 16)) ?_)) ?_
  · have eq : frameBase p + 0 = p.stackBase profile + BitVec.ofNat 64 128 := by
      unfold frameBase Buffers.stackBase
      rw [sz.stack]
      bv_omega
    rw [eq]
    exact Or.inr (Or.inr (g.frameRead (d := 128) (w := 16) (by rw [sz.stack, sz.caller]; decide) (by decide)))
  refine Scoped.cons (g.event .wrapper (d := 316) (w := 4) (by rw [sz.wrapper]; decide) (by decide) noneAllowed) ?_
  exact Scoped.empty

end Quic.ConnFree.ARM64
