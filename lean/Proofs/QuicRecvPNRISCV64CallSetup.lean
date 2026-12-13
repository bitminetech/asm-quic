import Proofs.QuicRecvPNRISCV64Above

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 1500000

theorem frameImmediate (g : Guest) (off : Nat) (imm : BitVec 12)
    (enc : sign_extend (m := 64) imm = BitVec.ofNat 64 off) :
    frameBase g + sign_extend (m := 64) imm = frameSlot g off := by rw [enc]; rfl

theorem savesAfterArgument {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {s : RAMMachine} (saved : ∀ j < 13, wordSaved g s j) (pc : Address) (width off : Nat)
    (bound : off = 112 ∨ off = 120) (value : Address) :
    ∀ j < 13, wordSaved g (afterStore g s pc width (frameSlot g off) value) j := by
  intro j pos arg known
  change liveWord g (patchWord (stage s pc width) (g.physicalAt (frameSlot g off)) value) (frameSlot g (8 * j)) = arg
  have write := frameWrite loaded off (by rcases bound with rfl | rfl <;> decide)
    (by omega)
  rw [patchWordOff loaded _ write value (frameSlotsApart loaded _ _ (by omega) (by omega) (by omega))]
  exact saved j pos arg known

theorem PublishHead.storeArgument {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {s : RAMMachine} {atOffset width off : Nat} (head : PublishHead l g atOffset s)
    (bound : off = 112 ∨ off = 120) (value : Address) :
    PublishHead l g (atOffset + width)
      (afterStore g s (addr l.actualEntry atOffset) width (frameSlot g off) value) := by
  have write := frameWrite loaded off (by rcases bound with rfl | rfl <;> decide)
    (by omega)
  exact ⟨head.site.afterStore (width := width) loaded _ _ write,
    afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) head.stack,
    afterStoreKnown _ _ _ _ _ _ _ _ (by decide) (by decide) head.seen,
    savesAfterArgument loaded head.saved _ _ _ bound _⟩

theorem PublishHead.withRegister {l : Load .linuxRV} {g : Guest}
    {s : RAMMachine} {off width : Nat} (head : PublishHead l g off s)
    (r : GPR) (value : Address) (move : Transient r.reg) (sp : x2.reg ≠ r.reg) (seen : x24.reg ≠ r.reg) :
    PublishHead l g (off + width) (afterRegister r s (addr l.actualEntry off) width value) :=
  ⟨head.site.afterRegister (width := width) r value move,
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) sp head.stack,
    afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) seen head.seen,head.saved⟩

theorem argumentValue {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (s : RAMMachine) (pc : Address) (width off : Nat) (bound : off = 112 ∨ off = 120) (value : Address) :
    liveWord g (afterStore g s pc width (frameSlot g off) value) (frameSlot g off) = value :=
  patchWordOn loaded _ (frameWrite loaded off (by rcases bound with rfl | rfl <;> decide) (by omega)) value

theorem argumentOther {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (s : RAMMachine) (pc : Address) (width off : Nat) (bound : off = 112 ∨ off = 120)
    (value : Address) :
    liveWord g (afterStore g s pc width (frameSlot g off) value) (frameSlot g (if off = 112 then 120 else 112)) =
      liveWord g s (frameSlot g (if off = 112 then 120 else 112)) := by
  have w := frameWrite loaded off (by rcases bound with rfl | rfl <;> decide) (by omega)
  apply patchWordOff loaded _ w value
  rcases bound with rfl | rfl <;> simp only [if_pos, show (120 : Nat) ≠ 112 by decide]
  all_goals exact frameSlotsApart loaded _ _ (by decide) (by decide) (by decide)

end Quic.RecvPN.RISCV64
