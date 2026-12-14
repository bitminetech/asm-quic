import Expected.QuicSetLossTimerRFCRISCV64Branch
import Expected.QuicSetLossTimerRFCRISCV64Scalar
import Reference.QuicSetLossTimer

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def atOffset (base : Word) (off : Nat) : Word := base + BitVec.ofNat 64 off

def setPC (s : RAMMachine) (base : Word) (off : Nat) : RAMMachine :=
  put s .PC (atOffset base off)

def stageAt (s : RAMMachine) (base : Word) (off : Nat) : RAMMachine :=
  put s .nextPC (atOffset base off)

def registerAt (s : RAMMachine) (base : Word) (off : Nat) (r : Register) (v : RegisterType r) : RAMMachine :=
  setPC (put (stageAt s base off) r v) base off

structure SiteGrant (mapping : LinuxMapping) (base : Word) (s : RAMMachine) (off : Nat) : Prop where
  aligned : Sail.BitVec.access (atOffset base off) 0 = 0#1
  compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s
  fetched : InitialFetchGranules mapping s (atOffset base off) (halfword off) (halfword (off + 2))

structure BranchGrant (mapping : LinuxMapping) (base : Word) (s : RAMMachine) (off target : Nat)
    : Prop where
  site : SiteGrant mapping base s off
  destination : Sail.BitVec.access (atOffset base target) 0 = 0#1
  noLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  stageCompressed : (currentlyEnabled .Ext_Zca).run (stageAt s base (off + 4)) =
    .ok true (stageAt s base (off + 4))

def lossChosen (base : Word) (s : RAMMachine) (candidate previous : Word) : RAMMachine :=
  let staged := stageAt s base 44
  if previous.toNat ≤ candidate.toNat then
    setPC (stageAt staged base 46) base 46
  else
    registerAt (setPC staged base 44) base 46 .x19 candidate

def lossSelectTrace (base candidate previous : Word) : List Event :=
  [(atOffset base 40, none, none)] ++
  (if candidate.toNat < previous.toNat then [(atOffset base 44, none, none)] else []) ++
  [(atOffset base 46, none, none), (atOffset base 48, none, none), (atOffset base 50, none, none)]

def LossSelectExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base index candidate previous : Word) (s : RAMMachine),
    let selected := lossChosen base s candidate previous
    let advanced := registerAt selected base 48 .x18 (index + 1)
    let checked := registerAt advanced base 50 .x5 3
    s.regs.get? .PC = some (atOffset base 40) →
    s.regs.get? .x19 = some previous →
    s.regs.get? .x18 = some index →
    s.regs.get? .x5 = some candidate →
    BranchGrant mapping base s 40 46 →
    (candidate.toNat < previous.toNat →
      SiteGrant mapping base (setPC (stageAt s base 44) base 44) 44) →
    SiteGrant mapping base selected 46 →
    SiteGrant mapping base advanced 48 →
    BranchGrant mapping base checked 50 20 →
    ∃ t, Fetched base s (lossSelectTrace base candidate previous) t ∧
      t.regs.get? .PC = some (atOffset base (if (index + 1).toNat < 3 then 20 else 54)) ∧
      t.regs.get? .x19 = some (earlier candidate previous) ∧
      t.regs.get? .x18 = some (index + 1) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧
      t.regs.get? .x9 = s.regs.get? .x9 ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
