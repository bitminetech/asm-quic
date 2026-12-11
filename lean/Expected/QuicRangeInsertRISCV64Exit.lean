import Expected.QuicRangeInsertRISCV64Entry

noncomputable section
namespace Quic.RangeInsert.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def exitRAM (c : RunContext) (s : RAMMachine) (i : Nat) (pn n : Address) : RAMMachine :=
  let dst := slotAddr c.space i
  patchWord (patchWord (patchWord s (c.physical dst) pn) (c.physical (dst+8)) pn)
    (c.physical (c.space+72)) (n+1)

def exitTrace (c : RunContext) (i : Nat) : List Event :=
  let dst := slotAddr c.space i
  [event c 32, event c 62, event c 66, event c 68 (some (.write dst)),
   event c 72 (some (.write (dst+8))), event c 76, event c 78 (some (.write (c.space+72)))] ++
    discardTrace c

def ExitExpected : Prop :=
  ∀ c s p, Platform c → LoopHead c p s p.index.toNat → p.index.toNat < 12 →
    s.regs.get? .x12 = some (packet c) →
    ∃ t, Traced c (exitTrace c p.index.toNat) s t ∧ Returned c t p.link 0 ∧
      t.mem = (exitRAM c s p.index.toNat (packet c) p.count).mem

end Quic.RangeInsert.RISCV64
