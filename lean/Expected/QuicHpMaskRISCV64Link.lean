import Expected.QuicHpMaskRISCV64

noncomputable section
namespace Quic.HpMask.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def callSite : Site := ⟨72, .base 0x5180b0ef, .JAL (46360, .Regidx 1)⟩

def linkedState (slide : Address) (s : RAMMachine) : RAMMachine :=
  let target := slide + Profile.ctr .linuxRiscv64
  let resume := slide + Profile.wrapper .linuxRiscv64 + 76#64
  put (put (put (put s .nextPC resume) .nextPC target) .x1 resume) .PC target

def LinkedCallExpected : Prop :=
  ∀ (slide : Address) (s : RAMMachine),
    s.regs.get? .PC = some (slide + Profile.wrapper .linuxRiscv64 + 72#64) →
    s.regs.get? .misa = some 0x800000000014112d#64 →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    (fetch ()).run s = .ok (.F_Base 0x5180b0ef) s →
    Sail.BitVec.access (slide + Profile.ctr .linuxRiscv64) 0 = 0#1 →
    Replay (slide + Profile.wrapper .linuxRiscv64) s 1 (linkedState slide s)

end Quic.HpMask.RISCV64
