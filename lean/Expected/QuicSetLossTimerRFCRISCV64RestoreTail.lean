import Expected.QuicSetLossTimerRFCRISCV64Restore
import Expected.QuicSetLossTimerRFCRISCV64StackRelease
import Expected.QuicSetLossTimerRFCRISCV64Return

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

def beforeRestore (mapping : LinuxMapping) (base sp : Word) : Nat → RAMMachine → RAMMachine
  | 0, s => s
  | n + 1, s =>
      if h : n < 5 then
        let i : Fin 5 := ⟨n, h⟩
        let next := base + BitVec.ofNat 64 (restoreOffset i + 2)
        let stage := put (beforeRestore mapping base sp n s) .nextPC next
        put (restored i stage (mappedBytes mapping (stackSlot sp i) 8)) .PC next
      else beforeRestore mapping base sp n s

def restoreTailTrace (base sp : Word) : List Event :=
  (List.finRange 5).map (fun i =>
    (base + BitVec.ofNat 64 (restoreOffset i), some (stackSlot sp i, 8), none)) ++
  [(base + 344, none, none), (base + 346, none, none)]

def restoreStage (base : Word) (s : RAMMachine) (i : Fin 5) : RAMMachine :=
  put s .nextPC (base + BitVec.ofNat 64 (restoreOffset i + 2))

structure RestoreLease (mapping : LinuxMapping) (base sp : Word) (s : RAMMachine)
    (i : Fin 5) where
  status : Word
  mode : SATPMode
  aligned : Sail.BitVec.access (base + BitVec.ofNat 64 (restoreOffset i)) 0 = 0#1
  feature : (currentlyEnabled .Ext_Zca).run s = .ok true s
  fetch : InitialFetchGranules mapping s (base + BitVec.ofNat 64 (restoreOffset i))
    (halfword (restoreOffset i)) (halfword (restoreOffset i + 2))
  unmasked : (transform_effective_address (.Virtaddr (stackSlot sp i)) (.Load .Data)).run (restoreStage base s i) =
    .ok (.Virtaddr (stackSlot sp i)) (restoreStage base s i)
  atStatus : (restoreStage base s i).regs.get? .mstatus = some status
  mprv : _get_Mstatus_MPRV status = 0#1
  user : (restoreStage base s i).regs.get? .cur_privilege = some .User
  translated : (translationMode .User).run (restoreStage base s i) = .ok mode (restoreStage base s i)
  ram : OrdinaryRead mapping (restoreStage base s i) (stackSlot sp i) 8 (.Load .Data)
  alignment : (stackSlot sp i).toNat % 8 = 0

def RestoreTailExpected : Prop :=
  ∀ (mapping : LinuxMapping) (base sp : Word) (s : RAMMachine),
    let loaded := beforeRestore mapping base sp 5 s
    let released := put (put (put loaded .nextPC (base + 346)) .x2 (sp + 64)) .PC (base + 346)
    let stage := put released .nextPC (base + 346 + 2)
    let jump := mappedBytes mapping (stackSlot sp 0) 8
    s.regs.get? .PC = some (base + 334) →
    s.regs.get? .x2 = some sp →
    (∀ i : Fin 5, RestoreLease mapping base sp (beforeRestore mapping base sp i.val s) i) →
    Sail.BitVec.access (base + 344) 0 = 0#1 →
    Sail.BitVec.access (base + 346) 0 = 0#1 →
    Sail.BitVec.access jump 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run loaded = .ok true loaded →
    (currentlyEnabled .Ext_Zca).run released = .ok true released →
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage →
    (currentlyEnabled .Ext_Zicfilp).run stage = .ok false stage →
    InitialFetchGranules mapping loaded (base + 344) (halfword 344) (halfword 346) →
    InitialFetchGranules mapping released (base + 346) (halfword 346) 0x0013 →
    ∃ t, Fetched base s (restoreTailTrace base sp) t ∧
      t = put (put stage .nextPC jump) .PC jump ∧
      t.regs.get? .PC = some jump ∧ t.regs.get? .x1 = some jump ∧
      t.regs.get? .x2 = some (sp + 64) ∧
      t.regs.get? .x18 = some (mappedBytes mapping (stackSlot sp 1) 8) ∧
      t.regs.get? .x19 = some (mappedBytes mapping (stackSlot sp 2) 8) ∧
      t.regs.get? .x20 = some (mappedBytes mapping (stackSlot sp 3) 8) ∧
      t.regs.get? .x9 = some (mappedBytes mapping (stackSlot sp 4) 8) ∧
      t.regs.get? .x10 = s.regs.get? .x10 ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.RISCV64
