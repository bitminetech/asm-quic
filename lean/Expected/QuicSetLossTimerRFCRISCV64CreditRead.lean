import Expected.QuicSetLossTimerRFCRISCV64DataRead

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def creditReadSite : Fin 6 → LoadSite
  | 0 => ⟨70, 4, 16, 9, 5⟩
  | 1 => ⟨78, 4, 72, 9, 5⟩
  | 2 => ⟨94, 4, 305, 31, 5⟩
  | 3 => ⟨112, 4, 313, 31, 5⟩
  | 4 => ⟨242, 4, 488, 20, 5⟩
  | _ => ⟨270, 4, 856, 9, 5⟩

def creditReadPointer (spec : LoadSite) (s : RAMMachine) : Option Word :=
  match spec.source with
  | 9 => s.regs.get? .x9
  | 20 => s.regs.get? .x20
  | _ => s.regs.get? .x31

def CreditReadExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base pointer : Word) (s : RAMMachine) (i : Fin 6)
    (status : Word) (mode : SATPMode),
    let spec := creditReadSite i
    let pc := base + BitVec.ofNat 64 spec.site
    let next := pc + BitVec.ofNat 64 spec.width
    let stage := put s .nextPC next
    let address := pointer + BitVec.ofNat 64 spec.displacement
    s.regs.get? .PC = some pc →
    creditReadPointer spec s = some pointer →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    InitialFetchGranules mapping s pc (halfword spec.site) (halfword (spec.site + 2)) →
    (transform_effective_address (.Virtaddr address) (.Load .Data)).run stage = .ok (.Virtaddr address) stage →
    stage.regs.get? .mstatus = some status →
    _get_Mstatus_MPRV status = 0#1 →
    stage.regs.get? .cur_privilege = some .User →
    (translationMode .User).run stage = .ok mode stage →
    OrdinaryRead mapping stage address 8 (.Load .Data) →
    address.toNat % 8 = 0 →
    ∃ t, Fetched base s [(pc, some (address, 8), none)] t ∧
      t = put (put stage .x5 (mappedBytes mapping address 8)) .PC next

end Quic.SetLossTimer.RFC9002.RISCV64
