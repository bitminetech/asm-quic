import Expected.QuicHpMaskRISCV64

noncomputable section
namespace Quic.HpMask.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def fallthrough (base : Address) (site : Site) : Address :=
  base + BitVec.ofNat 64 (site.offset + site.encoding.width)

def staged (base : Address) (site : Site) (s : RAMMachine) : RAMMachine :=
  put s .nextPC (fallthrough base site)

def LiveSite (base : Address) (site : Site) (s : RAMMachine) : Prop :=
  s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) ∧
  s.regs.get? .misa = some 0x800000000014112d#64 ∧
  (currentlyEnabled .Ext_Zicfilp).run s = .ok false s ∧
  (fetch ()).run s = .ok site.encoding.fetchResult s

def FallthroughExpected : Prop :=
  ∀ {base : Address} {site : Site} {s t : RAMMachine},
    site ∈ sites → LiveSite base site s →
    (execute site.instr).run (staged base site s) = .ok (.Retire_Success ()) t →
    t.regs.get? .nextPC = some (fallthrough base site) →
    Replay base s 1 (put t .PC (fallthrough base site))

def LoadEffectExpected : Prop :=
  ∀ (s : RAMMachine) (src dst : regidx) (imm : BitVec 12) (word : Address) (t : RAMMachine),
  (vmem_read src (sign_extend (m := 64) imm) 8 (.Load .Data) false false false).run s =
    .ok (.Ok word) s →
  (wX_bits dst word).run s = .ok () t →
  (execute_LOAD imm src dst false 8).run s = .ok (.Retire_Success ()) t

def StoreEffectExpected : Prop :=
  ∀ (s : RAMMachine) (src dst : regidx) (imm : BitVec 12) (word : Address) (t : RAMMachine),
  (rX_bits src).run s = .ok word s →
  (vmem_write dst (sign_extend (m := 64) imm) 8 word (.Store .Data) false false false).run s =
    .ok (.Ok true) t →
  (execute_STORE imm src dst 8).run s = .ok (.Retire_Success ()) t

end Quic.HpMask.RISCV64
