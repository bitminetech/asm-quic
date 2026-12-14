import Expected.QuicMayElicitRVMiddle

noncomputable section
namespace Quic.MayElicit.RVImage

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def ExitFrame (m : Resume) (phys : Address) (s : RAMMachine) : Prop :=
  (∀ r ∉ Register.x1 :: Register.x2 :: scratch, s.regs.get? r = m.start.regs.get? r) ∧
  ∀ i, (∀ j, j < 8 → i ≠ (phys + BitVec.ofNat 64 j).toNat) → s.mem[i]? = m.start.mem[i]?

structure SuffixEntry (m : Resume) (phys : Address) : Prop extends MiddleEntry m where
  outputAligned : (spill m 32).toNat % 8 = 0
  savedAligned : (m.sp + 48).toNat % 8 = 0
  targetAligned : Sail.BitVec.access (spill m 48) 0 = 0#1
  write : ∀ s, Preserved m s → OrdinaryWordWrite s (spill m 32) phys
  restore : ∀ s, ExitFrame m phys s → ReadGrant m s (m.sp + 48)
  exec : ∀ i : Nat, 124 ≤ i → i < 136 → m.mapping.executable (atOffset i)
  image : ∀ s, ExitFrame m phys s → ∀ off ∈ [124, 128, 130, 132, 134],
    InitialFetchGranules m.mapping s (atOffset off) (halfword off) (halfword (off + 2))

def SuffixExpected : Prop :=
  ∀ m phys, SuffixEntry m phys → RingCutpoint (resumeInput m) (spill m 40) →
    ∃ t, (suffixSteps 34).run m.start = .ok true t ∧ ExitFrame m phys t ∧
      t.regs.get? .PC = some (spill m 48) ∧ t.regs.get? .x1 = some (spill m 48) ∧
      t.regs.get? .x2 = some (m.sp + 64) ∧ t.regs.get? .x10 = some 0 ∧
      t.mem = (patchWord m.start phys (decisionWord (resumeInput m)).toBitVec).mem

end Quic.MayElicit.RVImage
