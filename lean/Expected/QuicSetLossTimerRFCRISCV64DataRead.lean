import Expected.QuicSetLossTimerRFCRISCV64Fetched

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

structure LoadSite where
  site : Nat
  width : Nat
  displacement : Nat
  source : BitVec 5
  destination : BitVec 5

def loadSite : Fin 13 → LoadSite
  | 0 => ⟨32, 2, 56, 2, 10⟩
  | 1 => ⟨36, 4, 56, 10, 5⟩
  | 2 => ⟨60, 4, 8, 9, 5⟩
  | 3 => ⟨150, 2, 56, 2, 10⟩
  | 4 => ⟨156, 4, 488, 20, 5⟩
  | 5 => ⟨170, 4, 72, 9, 5⟩
  | 6 => ⟨198, 2, 56, 2, 10⟩
  | 7 => ⟨204, 4, 64, 20, 5⟩
  | 8 => ⟨250, 4, 16, 9, 5⟩
  | 9 => ⟨258, 4, 72, 9, 5⟩
  | 10 => ⟨296, 2, 56, 2, 10⟩
  | 11 => ⟨302, 2, 40, 2, 5⟩
  | _ => ⟨304, 4, 0, 5, 5⟩

def loadPointer (spec : LoadSite) (s : RAMMachine) : Option Word :=
  match spec.source with
  | 2 => s.regs.get? .x2
  | 5 => s.regs.get? .x5
  | 9 => s.regs.get? .x9
  | 10 => s.regs.get? .x10
  | _ => s.regs.get? .x20

def loadedValue (spec : LoadSite) (s : RAMMachine) (value : Word) : RAMMachine :=
  if spec.destination = 10 then put s .x10 value else put s .x5 value

def DataReadExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base pointer : Word) (s : RAMMachine) (i : Fin 13)
    (status : Word) (mode : SATPMode),
    let spec := loadSite i
    let pc := base + BitVec.ofNat 64 spec.site
    let next := pc + BitVec.ofNat 64 spec.width
    let stage := put s .nextPC next
    let address := pointer + BitVec.ofNat 64 spec.displacement
    s.regs.get? .PC = some pc →
    loadPointer spec s = some pointer →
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
      t = put (loadedValue spec stage (mappedBytes mapping address 8)) .PC next

end Quic.SetLossTimer.RFC9002.RISCV64
