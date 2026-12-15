import Proofs.QuicOnCloseARM64Effect
import Proofs.QuicOnCloseUntouched

namespace Quic.OnClose.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)
variable (c)

theorem flagValue (h : Back c t es) (yes : c.d.d.v.answer ≠ 0) :
    t.mem.read64 c.d.flagAddr = c.d.flags c.d.d.v.answer := by
  rw [(after c h).read64 _ (c.loans.quietWord (flagsFit c.d yes).1)]
  exact (congrArg Fields.flags (c.values.2.2 yes)).symm

theorem frameWord (h : Back c t es) {i : Nat} (hi : i+8 ≤ 48)
    (sep : i+8 ≤ 16 ∨ 24 ≤ i) :
    t.mem.read64 (atByte c.d.base i) = (launch c).mem.read64 (atByte c.d.base i) := by
  apply (changes c h).read64
  intro j hj
  have sz : ownSize os.profile = 48 := by cases os <;> rfl
  exact c.loans.untouched (k := 16) (outputEq c) (by decide)
    (by omega) sep hj

theorem untouched {i j : Nat} (h : i+8 ≤ j) (max : j ≤ 32) (m : Memory) (v : Address) :
    (m.write64 (atByte c.d.base j) v).read64 (atByte c.d.base i) =
      m.read64 (atByte c.d.base i) := by
  let r := fun x => ∃ k : Nat, k < 8 ∧ x = atByte (atByte c.d.base j) k
  have f : MemoryFrame r m (m.write64 (atByte c.d.base j) v) :=
    MemoryFrame.word _ _ _ (fun a ha => ⟨a,ha,rfl⟩)
  apply f.read64
  rintro a ha ⟨b,hb,eq⟩
  unfold atByte at eq
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at eq
  have same : BitVec.ofNat 64 (i + a) = BitVec.ofNat 64 (j + b) := by bv_omega
  have e := congrArg BitVec.toNat same
  simp only [BitVec.toNat_ofNat] at e
  omega

theorem reloaded (h : Back c t es) :
    t.mem.read64 c.d.base = reg c.s 29 ∧ t.mem.read64 (c.d.base+8) = c.d.ret ∧
    t.mem.read64 (c.d.base+24) = c.d.d.b.state ∧ t.mem.read64 (c.d.base+32) = c.d.event := by
  have savedEq (i : Nat) (hi : i+8 ≤ 16) :
      t.mem.read64 (atByte c.d.base i) = (saved c).read64 (atByte c.d.base i) := by
    rw [frameWord c h (by omega) (.inl hi)]
    refine (untouched c (i := i) (j := 32) (by omega) (by decide) (spill c).mem c.d.event).trans ?_
    exact untouched c (i := i) (j := 24) (by omega) (by decide) (saved c) c.d.d.b.state
  have left := (savedEq 0 (by decide)).trans
    (untouched c (i := 0) (j := 8) (by decide) (by decide) (c.s.mem.write64 c.d.base (reg c.s 29)) c.d.ret)
  simp only [atByte,BitVec.add_zero] at left
  exact ⟨left.trans (Slot.ARM64.word_roundtrip _ _ _),
    (savedEq 8 (by decide)).trans (Slot.ARM64.word_roundtrip _ _ _),
    (frameWord c h (i := 24) (by decide) (by decide)).trans
      ((untouched c (i := 24) (j := 32) (by decide) (by decide) (spill c).mem c.d.event).trans
        (Slot.ARM64.word_roundtrip _ _ _)),
    (frameWord c h (i := 32) (by decide) (by decide)).trans (Slot.ARM64.word_roundtrip _ _ _)⟩

end Quic.OnClose.ARM64
