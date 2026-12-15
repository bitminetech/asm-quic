import Expected.QuicSetLossTimerRFCRISCV64Stack

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def restoreOffset (i : Fin 5) : Nat := 334 + 2 * i.val

def restored (i : Fin 5) (s : RAMMachine) (value : Word) : RAMMachine :=
  match i with
  | 0 => put s .x1 value
  | 1 => put s .x18 value
  | 2 => put s .x19 value
  | 3 => put s .x20 value
  | _ => put s .x9 value

def RestoreExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp value : Word) (s : RAMMachine) (i : Fin 5),
    let pc := base + BitVec.ofNat 64 (restoreOffset i)
    let next := base + BitVec.ofNat 64 (restoreOffset i + 2)
    let stage := put s .nextPC next
    s.regs.get? .PC = some pc →
    s.regs.get? .x2 = some sp →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    InitialFetchGranules mapping s pc (halfword (restoreOffset i)) (halfword (restoreOffset i + 2)) →
    (vmem_read (.Regidx 2) (BitVec.ofNat 64 (8 * i.val)) 8
      (.Load .Data) false false false).run stage = .ok (.Ok value) stage →
    ∃ t, Fetched base s [(pc, some (stackSlot sp i, 8), none)] t ∧
      t = put (restored i stage value) .PC next

def RestoreMappedExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp : Word) (s : RAMMachine) (i : Fin 5)
    (status : Word) (mode : SATPMode),
    let pc := base + BitVec.ofNat 64 (restoreOffset i)
    let next := base + BitVec.ofNat 64 (restoreOffset i + 2)
    let stage := put s .nextPC next
    let addr := stackSlot sp i
    s.regs.get? .PC = some pc →
    s.regs.get? .x2 = some sp →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    InitialFetchGranules mapping s pc (halfword (restoreOffset i)) (halfword (restoreOffset i + 2)) →
    (transform_effective_address (.Virtaddr addr) (.Load .Data)).run stage =
      .ok (.Virtaddr addr) stage →
    stage.regs.get? .mstatus = some status →
    _get_Mstatus_MPRV status = 0#1 →
    stage.regs.get? .cur_privilege = some .User →
    (translationMode .User).run stage = .ok mode stage →
    OrdinaryRead mapping stage addr 8 (.Load .Data) →
    addr.toNat % 8 = 0 →
    ∃ t, Fetched base s [(pc, some (addr, 8), none)] t ∧
      t = put (restored i stage (mappedBytes mapping addr 8)) .PC next

end Quic.SetLossTimer.RFC9002.RISCV64
