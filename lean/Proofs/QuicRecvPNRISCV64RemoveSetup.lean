import Proofs.QuicRecvPNRISCV64Bridge
import Proofs.QuicRecvPNRISCV64InsertLink

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 400000

structure RemoveCallHead (l : Load .linuxRV) (g : Guest) (i : Nat) (s : RAMMachine) : Prop where
  ready : PublishHead l g 122 s
  space : x10.has s g.layout.space.base
  index : x11.has s (frameSlot g 112)
  indexWord : liveWord g s (frameSlot g 112) = BitVec.ofNat 64 i
  countWord : liveWord g s (addr g.layout.space.base countOffset) = machineCount g

def removeSetupEvents (l : Load .linuxRV) (g : Guest) (i : Nat) : List Access :=
  [event (addr l.actualEntry 112) 4 none (some (slot g i,8)),
   event (addr l.actualEntry 116) 2, event (addr l.actualEntry 118) 2 none (some (frameSlot g 112,8)),
   event (addr l.actualEntry 120) 2]

theorem countSlotApart {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (i : Nat) (idx : i < 12) : ∀ x < 8, ∀ y < 8,
      addr (addr g.layout.space.base countOffset) x ≠ addr (slot g i) y := by
  have a := countNoWrap loaded
  have b := slotNoWrap loaded i 0 idx (Or.inl rfl)
  simp only [addr, BitVec.add_zero] at b
  have fit := spaceSizeBound loaded
  change g.layout.space.base.toNat + 496 ≤ 2^64 at fit
  intro x xb y yb eq
  have n := congrArg BitVec.toNat eq
  have cnt : (addr g.layout.space.base countOffset).toNat = g.layout.space.base.toNat + 72 :=
    addrNat _ 72 (by omega)
  rw [addrNat (addr g.layout.space.base countOffset) x (by omega),
    addrNat (slot g i) y (by omega), cnt, slotsZero loaded i idx] at n
  unfold slotAddress rangesOffset at n
  omega

theorem countAfterSlot {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (s : RAMMachine) (pc : Address) (width i : Nat) (idx : i < 12) (value : Address) :
    liveWord g (afterStore g s pc width (slot g i) value) (addr g.layout.space.base countOffset) =
      liveWord g s (addr g.layout.space.base countOffset) := by
  have grant : MayWrite g (slot g i) := by
    simpa only [addr, BitVec.add_zero] using slotWrite loaded i 0 idx (Or.inl rfl)
  exact patchWordOff loaded (stage s pc width) grant value (countSlotApart loaded i idx)

theorem setupRemove {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : BridgeHead l g i s) (bound : i < 12)
    (count : liveWord g s (addr g.layout.space.base countOffset) = machineCount g) :
    ∃ t u, Fragment l g s (removeSetupEvents l g i) [] t ∧ RemoveCallHead l g (i + 1) t ∧
      (∀ a < 2^64, bytesAt g u a =
        wordStore (bytesAt g s) (slotAddress g.layout.space.base.toNat i) (lowerWord g (i + 1)).toNat a) ∧
      ∀ a, ¬ (localStack .linuxRV g.stack).Contains a → liveByte g t a = liveByte g u a := by
  let lo := lowerWord g (i + 1)
  let n := BitVec.ofNat 64 (i + 1)
  let a := afterStore g s (addr l.actualEntry 112) 4 (slot g i) lo
  let b := afterRegister x10 a (addr l.actualEntry 116) 2 g.layout.space.base
  let c := afterStore g b (addr l.actualEntry 118) 2 (frameSlot g 112) n
  let t := afterRegister x11 c (addr l.actualEntry 120) 2 (frameSlot g 112)
  have pointer : slot g i + sign_extend (m := 64) (0 : BitVec 12) = slot g i := by
    change slot g i + 0#64 = _
    exact BitVec.add_zero _
  have grant : MayWrite g (slot g i) := by
    simpa only [addr, BitVec.add_zero] using slotWrite loaded i 0 bound (Or.inl rfl)
  have write := storeAt (width := 4) loaded head.publish.site x5 x30 0 _ _ head.cell head.oldLo
    (by decide) (by decide) (by decide) rfl (by rw [pointer]; exact grant)
  rw [pointer] at write
  have p : PublishHead l g 116 a := ⟨head.publish.site.afterStore (width := 4) loaded _ _ grant,
    afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) head.publish.stack,
    afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) head.publish.seen, by
      have preserved := savedAfterSlot loaded head.publish.saved (addr l.actualEntry 112) 4 i 0 bound (Or.inl rfl) lo
      simpa only [addr, BitVec.add_zero] using preserved⟩
  have aSpace : x19.has a g.layout.space.base :=
    afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) head.space
  have move := moveAt (width := 2) loaded p.site x19 x10 _ aSpace (by decide) (by decide) (by decide) rfl
  have q : PublishHead l g 118 b := p.withRegister (width := 2) x10 _ (by simp [x10, Transient, ScratchRegister])
    (by decide) (by decide)
  have aIdx : x29.has a n := afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) head.next
  have bIdx : x29.has b n := afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) aIdx
  have imp := frameImmediate g 112 112 (by decide)
  have write112 := frameWrite loaded 112 (by decide) (by decide)
  have saveIdx := storeAt (width := 2) loaded q.site x2 x29 112 _ _ q.stack bIdx
    (by decide) (by decide) (by decide) rfl (by rw [imp]; exact write112)
  rw [imp] at saveIdx
  have r : PublishHead l g 120 c := q.storeArgument (width := 2) loaded (Or.inl rfl) _
  have ptr := addiAt (width := 2) loaded r.site x2 x11 112 _ r.stack (by decide) (by decide) (by decide) rfl
  rw [imp] at ptr
  have bSpace : x10.has b g.layout.space.base := afterRegisterKnown _ _ _ _ _ (by decide)
  have cSpace : x10.has c g.layout.space.base := afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) bSpace
  have noOverlap := frameDataApart loaded (widenSpaceFits loaded (spaceWord loaded 72 (by decide) (by decide)).2)
    (by simp) 112 (by decide)
  have newCount : liveWord g c (addr g.layout.space.base countOffset) = machineCount g := by
    exact (patchWordOff loaded (stage b (addr l.actualEntry 118) 2) write112 n
      (fun i hi j hj eq => noOverlap j hj i hi eq.symm)).trans
        ((countAfterSlot loaded s (addr l.actualEntry 112) 4 i bound lo).trans count)
  refine ⟨t, a, ((write.append move).append saveIdx).append ptr, ⟨
    r.withRegister (width := 2) x11 _ (by simp [x11, Transient, ScratchRegister]) (by decide) (by decide),
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide) cSpace,
    afterRegisterKnown _ _ _ _ _ (by decide), argumentValue loaded b _ _ _ (Or.inl rfl) n, newCount⟩, ?_, ?_⟩
  · intro p ok
    have h := afterStoreBytes loaded s (addr l.actualEntry 112) 4 grant
      (by simpa only [addr, BitVec.add_zero] using slotNoWrap loaded i 0 bound (Or.inl rfl)) lo p ok
    rw [slotsZero loaded i bound] at h
    exact h
  · intro p out
    exact patchByteOutside loaded (stage b (addr l.actualEntry 118) 2) write112 n (x := p)
      (fun j hj eq => out (eq.symm ▸ frameSlotMember loaded 112 (by decide) j hj))

end Quic.RecvPN.RISCV64
