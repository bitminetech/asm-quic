import Expected.QuicSetLossTimerRISCV64Entry
import Expected.QuicSetLossTimerRISCV64Dispatch
import Expected.QuicSetLossTimerRISCV64Epilogue

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

structure EntryAccess (base sp conn clock : Word) (s : RAMMachine) where
  mapping : LinuxMapping
  values : Nat → Word
  physical : Nat → Word
  clockPhysical : Word
  allocate : SiteGrant mapping base s 0
  spill : ∀ i : Fin 5, let before := entrySaved base sp s values physical i.val
    let staged := stageAt before base (saveOffset i + 2)
    SiteGrant mapping base before (saveOffset i) ∧
    (rX_bits (.Regidx (savedRegister i))).run staged = .ok (values i.val) staged ∧
    OrdinaryWordWrite staged (stackSlot sp i) (physical i.val) ∧
    (stackSlot sp i).toNat % 8 = 0
  setup :
    let saved := entrySaved base sp s values physical 5
    let connected := registerAt saved base 14 .x9 conn
    let clockSaved := setPC (patchWord (stageAt connected base 16) clockPhysical clock) base 16
    let initialized := registerAt clockSaved base 18 .x19 unset
    SiteGrant mapping base saved 12 ∧
    SiteGrant mapping base connected 14 ∧
    OrdinaryWordWrite (stageAt connected base 16) (sp + 40) clockPhysical ∧
    (sp + 40).toNat % 8 = 0 ∧
    SiteGrant mapping base clockSaved 16 ∧ SiteGrant mapping base initialized 18

structure EpilogueAccess (base conn sp value : Word) (s : RAMMachine) where
  mapping : LinuxMapping
  physical : Word
  restores : ∀ i : Fin 5,
    let start := statusState (commitMemoryState (commitAddressState s base conn) base physical value) base
    RestoreLease mapping base sp (beforeRestore mapping base sp i.val start) i
  cache :
    let addressed := commitAddressState s base conn
    let written := commitMemoryState addressed base physical value
    let storeStage := put addressed .nextPC (base + 248)
    let start := statusState written base
    let loaded := beforeRestore mapping base sp 5 start
    let released := put (put (put loaded .nextPC (base + 262)) .x2 (sp + 64)) .PC (base + 262)
    let stage := put released .nextPC (base + 262 + 2)
    let jump := mappedBytes mapping (stackSlot sp 0) 8
    (∀ off : Fin 3, Sail.BitVec.access (base + [240, 244, 248][off.val]'(by exact off.isLt)) 0 = 0#1) ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zca).run addressed = .ok true addressed ∧
    (currentlyEnabled .Ext_Zca).run written = .ok true written ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s ∧
    (currentlyEnabled .Ext_Zicfilp).run addressed = .ok false addressed ∧
    InitialFetchGranules mapping s (base + 240) (halfword 240) (halfword 242) ∧
    InitialFetchGranules mapping addressed (base + 244) (halfword 244) (halfword 246) ∧
    InitialFetchGranules mapping written (base + 248) (halfword 248) (halfword 250) ∧
    OrdinaryWordWrite storeStage (conn + 2304) physical ∧
    (conn + 2304).toNat % 8 = 0 ∧
    Sail.BitVec.access (base + 260) 0 = 0#1 ∧
    Sail.BitVec.access (base + 262) 0 = 0#1 ∧
    Sail.BitVec.access jump 0 = 0#1 ∧
    (currentlyEnabled .Ext_Zca).run loaded = .ok true loaded ∧
    (currentlyEnabled .Ext_Zca).run released = .ok true released ∧
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage ∧
    (currentlyEnabled .Ext_Zicfilp).run stage = .ok false stage ∧
    InitialFetchGranules mapping loaded (base + 260) (halfword 260) (halfword 262) ∧
    InitialFetchGranules mapping released (base + 262) (halfword 262) 0x0013

def RestoredFrame (mapping : LinuxMapping) (sp : Word) (original : RAMMachine) : Prop :=
  original.regs.get? .x1 = some (mappedBytes mapping (stackSlot sp 0) 8) ∧
  original.regs.get? .x18 = some (mappedBytes mapping (stackSlot sp 1) 8) ∧
  original.regs.get? .x19 = some (mappedBytes mapping (stackSlot sp 2) 8) ∧
  original.regs.get? .x20 = some (mappedBytes mapping (stackSlot sp 3) 8) ∧
  original.regs.get? .x9 = some (mappedBytes mapping (stackSlot sp 4) 8)

structure ExecutionAccess (base stack conn clock : Word) (r : Recovery) (s : RAMMachine) where
  prologue : EntryAccess base (stack - 64) conn clock s
  body : ∀ entered, Fetched base s (entryTrace base (stack - 64)) entered →
    Nonempty (DispatchAccess base (stack - 64) conn clock r entered)
  finish : ∀ entered ready (dispatch : DispatchAccess base (stack - 64) conn clock r entered),
    Fetched base s (entryTrace base (stack - 64)) entered →
    DispatchFetched base (stack - 64) conn clock r entered ready dispatch →
    ∃ access : EpilogueAccess base conn (stack - 64) (choose r) ready,
      RestoredFrame access.mapping (stack - 64) s

def TimerExecutionExpected : Prop :=
  ∀ (base stack conn clock : Word) (r : Recovery) (s : RAMMachine),
    s.regs.get? .PC = some base →
    s.regs.get? .x2 = some stack → s.regs.get? .x10 = some conn → s.regs.get? .x11 = some clock →
    ExecutionAccess base stack conn clock r s →
    ∃ entered ready t, ∃ dispatch : DispatchAccess base (stack - 64) conn clock r entered,
      ∃ access : EpilogueAccess base conn (stack - 64) (choose r) ready,
      Fetched base s (entryTrace base (stack - 64)) entered ∧
      DispatchFetched base (stack - 64) conn clock r entered ready dispatch ∧
      Fetched base ready (finishTrace base conn (stack - 64)) t ∧
      t.regs.get? .PC = s.regs.get? .x1 ∧ t.regs.get? .x1 = s.regs.get? .x1 ∧
      t.regs.get? .x2 = some stack ∧ t.regs.get? .x10 = some (reference r).1 ∧
      t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧
      t.regs.get? .x20 = s.regs.get? .x20 ∧ t.regs.get? .x9 = s.regs.get? .x9 ∧
      t.mem = (patchWord ready access.physical (reference r).2).mem

end Quic.SetLossTimer.RISCV64
