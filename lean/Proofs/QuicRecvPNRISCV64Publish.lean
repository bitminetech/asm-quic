import Proofs.QuicRecvPNRISCV64Walk
import Proofs.QuicRecvPNRISCV64Restore

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 1700000

structure PublishHead (l : Load .linuxRV) (g : Guest) (off : Nat) (s : RAMMachine) : Prop where
  site : AtSite l g .receiver off s
  stack : x2.has s (frameBase g)
  seen : x24.has s g.layout.seen.base
  saved : ∀ j < 13, wordSaved g s j

theorem BodyPrepared.publishHead {l : Load .linuxRV} {g : Guest} {off : Nat} {s : RAMMachine}
    (p : BodyPrepared l g off s) : PublishHead l g off s :=
  ⟨p.site,p.sp,p.seen,p.saved⟩

def publishEvents (l : Load .linuxRV) (g : Guest) (seen : Bool) : List Access :=
  if seen then [event (addr l.actualEntry 172) 2,
    event (addr l.actualEntry 174) 4 none (some (g.layout.seen.base,8))]
  else [event (addr l.actualEntry 166) 4 none (some (g.layout.seen.base,8)), event (addr l.actualEntry 170) 2]

private theorem savesAfterSeen {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {s : RAMMachine} (saved : ∀ j < 13, wordSaved g s j) (pc : Address) (width : Nat) (value : Address) :
    ∀ j < 13, wordSaved g (afterStore g s pc width g.layout.seen.base value) j := by
  intro j bound v known
  change liveWord g (patchWord (stage s pc width) (g.physicalAt g.layout.seen.base) value) (frameSlot g (8 * j)) = v
  rw [patchWordOff loaded _ (seenWrite loaded) value (frameDataApart loaded (seenFits loaded) (by simp) _ (by omega))]
  exact saved j bound v known

theorem publishSeen {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {s : RAMMachine} (isSeen : Bool) (head : PublishHead l g (if isSeen then 172 else 166) s) :
    ∃ t, Fragment l g s (publishEvents l g isSeen) [] t ∧ PublishHead l g 178 t ∧
      ∀ a < 2^64, bytesAt g t a =
        wordStore (bytesAt g s) g.layout.seen.base.toNat (if isSeen then 1 else 0) a := by
  have ptr : g.layout.seen.base + sign_extend (m := 64) (0 : BitVec 12) = g.layout.seen.base := by
    change g.layout.seen.base + 0#64 = _
    exact BitVec.add_zero _
  have permission := seenWrite loaded
  cases isSeen
  · change PublishHead l g 166 s at head
    let q := afterStore g s (addr l.actualEntry 166) 4 g.layout.seen.base 0
    let t := afterJump q (addr l.actualEntry 170) (addr l.actualEntry 178) 2
    have step0 := storeZeroAt (width := 4) loaded head.site x24 0 _ head.seen (by decide) (by decide) rfl
      (by rw [ptr]; exact permission)
    rw [ptr] at step0
    have site : AtSite l g .receiver 170 q := head.site.afterStore (width := 4) loaded _ _ permission
    have j := jumpAt (width := 2) loaded site 8 (addr l.actualEntry 178)
      (immediateJump l.actualEntry 170 178 8 (by decide))
      (siteAligned loaded .receiver 178 (by decide)) (by decide) rfl
    have stack : x2.has q (frameBase g) :=
      afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) head.stack
    have seen : x24.has q g.layout.seen.base :=
      afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) head.seen
    refine ⟨t, step0.append j, ⟨afterJumpSite (dst := 178) (width := 2) site,
      afterJumpKnown _ (by decide) (by decide) stack, afterJumpKnown _ (by decide) (by decide) seen,
      savesAfterSeen loaded head.saved _ _ _⟩, ?_⟩
    intro a valid
    exact afterStoreBytes loaded s _ _ permission (seenNoWrap loaded) 0 a valid
  · change PublishHead l g 172 s at head
    let q := afterRegister x5 s (addr l.actualEntry 172) 2 1
    let t := afterStore g q (addr l.actualEntry 174) 4 g.layout.seen.base 1
    have step0 := liAt (width := 2) loaded head.site x5 1 (by decide) (by decide) rfl
    have site : AtSite l g .receiver 174 q := head.site.afterRegister (width := 2) x5 1 (by simp [x5, Transient, ScratchRegister])
    have seen : x24.has q g.layout.seen.base :=
      afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) head.seen
    have stack : x2.has q (frameBase g) :=
      afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) head.stack
    have source : x5.has q 1 := afterRegisterKnown _ _ _ _ _ (by decide)
    have step1 := storeAt (width := 4) loaded site x24 x5 0 _ 1 seen source (by decide) (by decide) (by decide) rfl
      (by rw [ptr]; exact permission)
    rw [ptr] at step1
    refine ⟨t, step0.append step1, ⟨site.afterStore (width := 4) loaded _ _ permission,
      afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) stack,
      afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) seen,
      savesAfterSeen loaded (s := q) head.saved _ _ _⟩, ?_⟩
    intro a valid
    exact afterStoreBytes loaded q _ _ permission (seenNoWrap loaded) 1 a valid

def statusEvents (l : Load .linuxRV) (legal : Bool) : List Access :=
  if legal then [event (addr l.actualEntry 178) 2,event (addr l.actualEntry 180) 2]
  else [event (addr l.actualEntry 182) 2]

theorem exitStatus {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (legal : Bool) {s : RAMMachine} (head : PublishHead l g (if legal then 178 else 182) s) :
    ∃ t, Fragment l g s (statusEvents l legal) [] t ∧
      RestoreHead l g (if legal then 0 else 2) 0 t ∧ bytesAt g t = bytesAt g s := by
  cases legal
  · change PublishHead l g 182 s at head
    let t := afterRegister x10 s (addr l.actualEntry 182) 2 2
    have step := liAt (width := 2) loaded head.site x10 2 (by decide) (by decide) rfl
    refine ⟨t, step, ⟨head.site.afterRegister (width := 2) x10 2 (by simp [x10, Transient, ScratchRegister]),
      afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) head.stack,
      head.saved, by intro j impossible; omega, afterRegisterKnown _ _ _ _ _ (by decide)⟩,rfl⟩
  · change PublishHead l g 178 s at head
    let q := afterRegister x10 s (addr l.actualEntry 178) 2 0
    let t := afterJump q (addr l.actualEntry 180) (addr l.actualEntry 184) 2
    have step := liAt (width := 2) loaded head.site x10 0 (by decide) (by decide) rfl
    have site : AtSite l g .receiver 180 q := head.site.afterRegister (width := 2) x10 0 (by simp [x10, Transient, ScratchRegister])
    have jump := jumpAt (width := 2) loaded site 4 (addr l.actualEntry 184)
      (immediateJump l.actualEntry 180 184 4 (by decide))
      (siteAligned loaded .receiver 184 (by decide)) (by decide) rfl
    have stack : x2.has q (frameBase g) :=
      afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) head.stack
    have result : x10.has q 0 := afterRegisterKnown _ _ _ _ _ (by decide)
    refine ⟨t, step.append jump, ⟨afterJumpSite (dst := 184) (width := 2) site,
      afterJumpKnown _ (by decide) (by decide) stack,head.saved, by intro j impossible; omega,
      afterJumpKnown _ (by decide) (by decide) result⟩,rfl⟩

end Quic.RecvPN.RISCV64
