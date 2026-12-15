import Proofs.QuicLayoutRVCheck

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

structure Returned (c : Context) (s t : RAMMachine) (k : Nat) : Prop where
  mem : t.mem = s.mem
  result : Arg.a0.read t = some (BitVec.ofNat 64 k)
  pc : t.regs.get? .PC = some c.continuation
  frame : ProtectedFrame c.footprint c.entry t

theorem okExit {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (s : RAMMachine) (start : AtSite entry.context s 282) :
    ∃ t, Fetched s [plain entry.context 81, plain entry.context 82] t ∧
      Returned entry.context s t 0 := by
  let c := entry.context
  let a := writeAt c s 284 .a0 0
  let t := returnAt c a 286
  have ready : AtSite c a 284 := writeAtSite start 284 .a0 0
  have set : BeforeReturn s [plain c 81] a :=
    retireSilent h (site 81) (siteListed 81) start rfl rfl .a0 0 (regAddi 0 .zero .a0 0 rfl rfl)
  have ret : Fetched a [plain c 82] t :=
    retireSilentReturn h (site 82) (siteListed 82) ready rfl rfl
  exact ⟨t, set.thenReturn ret, (returnMemory ..).trans (memory_writeAt ..),
    by simp only [t, returnRegister, a]; layout_reg,
    read_put _ _ _, returnFrame ready 286⟩

theorem smallExit {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (s : RAMMachine) (start : AtSite entry.context s 286) :
    ∃ t, Fetched s [plain entry.context 83, plain entry.context 84] t ∧
      Returned entry.context s t 1 := by
  let c := entry.context
  let a := writeAt c s 288 .a0 1
  let t := returnAt c a 290
  have ready : AtSite c a 288 := writeAtSite start 288 .a0 1
  have set : BeforeReturn s [plain c 83] a :=
    retireSilent h (site 83) (siteListed 83) start rfl rfl .a0 1 (regAddi 1 .zero .a0 0 rfl rfl)
  have ret : Fetched a [plain c 84] t :=
    retireSilentReturn h (site 84) (siteListed 84) ready rfl rfl
  exact ⟨t, set.thenReturn ret, (returnMemory ..).trans (memory_writeAt ..),
    by simp only [t, returnRegister, a]; layout_reg,
    read_put _ _ _, returnFrame ready 290⟩

theorem invalidExit {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (s : RAMMachine) (start : AtSite entry.context s 290) :
    ∃ t, Fetched s [plain entry.context 85, plain entry.context 86] t ∧
      Returned entry.context s t 6 := by
  let c := entry.context
  let a := writeAt c s 292 .a0 6
  let t := returnAt c a 294
  have ready : AtSite c a 292 := writeAtSite start 292 .a0 6
  have set : BeforeReturn s [plain c 85] a :=
    retireSilent h (site 85) (siteListed 85) start rfl rfl .a0 6 (regAddi 6 .zero .a0 0 rfl rfl)
  have ret : Fetched a [plain c 86] t :=
    retireSilentReturn h (site 86) (siteListed 86) ready rfl rfl
  exact ⟨t, set.thenReturn ret, (returnMemory ..).trans (memory_writeAt ..),
    by simp only [t, returnRegister, a]; layout_reg,
    read_put _ _ _, returnFrame ready 294⟩

end Quic.Layout.RISCV64
