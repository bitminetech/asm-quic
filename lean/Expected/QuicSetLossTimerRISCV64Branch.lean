import Expected.QuicSetLossTimerRISCV64

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

structure BranchSite where
  site : Nat
  target : Nat
  kind : bop
  left : BitVec 5
  right : BitVec 5

def branchSite : Fin 16 → BranchSite
  | 0 => ⟨40, 46, .BGEU, 5, 19⟩
  | 1 => ⟨50, 20, .BLTU, 18, 5⟩
  | 2 => ⟨56, 240, .BNE, 19, 5⟩
  | 3 => ⟨66, 240, .BGEU, 5, 6⟩
  | 4 => ⟨94, 162, .BEQ, 5, 0⟩
  | 5 => ⟨100, 116, .BNE, 18, 6⟩
  | 6 => ⟨112, 162, .BEQ, 5, 0⟩
  | 7 => ⟨144, 154, .BLTU, 5, 10⟩
  | 8 => ⟨150, 156, .BNE, 5, 6⟩
  | 9 => ⟨156, 162, .BGEU, 5, 19⟩
  | 10 => ⟨166, 72, .BLTU, 18, 5⟩
  | 11 => ⟨172, 240, .BNE, 19, 5⟩
  | 12 => ⟨180, 240, .BNE, 5, 0⟩
  | 13 => ⟨192, 240, .BNE, 5, 0⟩
  | 14 => ⟨226, 236, .BLTU, 5, 10⟩
  | _ => ⟨232, 238, .BNE, 5, 6⟩

def takeBranch (kind : bop) (lhs rhs : Word) : Bool :=
  match kind with
  | .BEQ => lhs == rhs
  | .BNE => lhs != rhs
  | .BGEU => decide (rhs.toNat ≤ lhs.toNat)
  | .BLTU => decide (lhs.toNat < rhs.toNat)
  | _ => false

def BranchExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base lhs rhs : Word) (s : RAMMachine) (i : Fin 16),
    let site := branchSite i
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

end Quic.SetLossTimer.RISCV64
