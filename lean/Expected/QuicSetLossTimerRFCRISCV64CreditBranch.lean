import Expected.QuicSetLossTimerRFCRISCV64Branch

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def creditBranchSite : Fin 7 → BranchSite
  | 0 => ⟨74, 136, .BEQ, 5, 0⟩
  | 1 => ⟨86, 136, .BNE, 5, 0⟩
  | 2 => ⟨124, 324, .BLTU, 28, 29⟩
  | 3 => ⟨128, 136, .BNE, 28, 29⟩
  | 4 => ⟨132, 324, .BLTU, 7, 6⟩
  | 5 => ⟨246, 324, .BNE, 5, 0⟩
  | _ => ⟨276, 324, .BNE, 5, 6⟩

def CreditBranchExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base lhs rhs : Word) (s : RAMMachine) (i : Fin 7),
    let site := creditBranchSite i
    let pc := base + BitVec.ofNat 64 site.site
    let target := base + BitVec.ofNat 64 site.target
    let fallthrough := pc + 4
    let stage := put s .nextPC fallthrough
    let take := takeBranch site.kind lhs rhs
    let next := if take then target else fallthrough
    s.regs.get? .PC = some pc →
    (rX_bits (.Regidx site.left)).run stage = .ok lhs stage →
    (rX_bits (.Regidx site.right)).run stage = .ok rhs stage →
    Sail.BitVec.access pc 0 = 0#1 →
    Sail.BitVec.access target 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword site.site) (halfword (site.site + 2)) →
    ∃ t, Fetched base s [(pc, none, none)] t ∧
      t = put (if take then put stage .nextPC target else stage) .PC next

end Quic.SetLossTimer.RFC9002.RISCV64
