import Expected.QuicHpMaskRISCV64

noncomputable section
namespace Quic.HpMask.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def statusSite : Site := ⟨76, .compressed 0xe519, .C_BNEZ (7, .Cregidx 2)⟩

def branchState (base : Address) (s : RAMMachine) (status : Address) : RAMMachine :=
  let staged := put s .nextPC (base + 78#64)
  if status = 0#64 then put staged .PC (base + 78#64)
  else put (put staged .nextPC (base + 90#64)) .PC (base + 90#64)

def StatusExpected : Prop :=
  ∀ (base : Address) (s : RAMMachine) (status : Address),
    s.regs.get? .PC = some (base + 76#64) → s.regs.get? .x10 = some status →
    s.regs.get? .misa = some 0x800000000014112d#64 →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    (fetch ()).run s = .ok (.F_RVC 0xe519) s →
    Sail.BitVec.access (base + 90#64) 0 = 0#1 →
    Replay base s 1 (branchState base s status)

end Quic.HpMask.RISCV64
