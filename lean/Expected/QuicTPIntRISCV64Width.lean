import Expected.QuicTPIntRISCV64Setup
import Expected.QuicTPIntRISCV64Jumps
import Expected.QuicTPIntReference
import Requirements.QuicVlenRISCV64

noncomputable section
namespace Quic.TPInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure WidthPlacement (s : RAMMachine) (base : Address) (v : SetupData)
    (c : Quic.Vlen.RISCV64.EntryContext) : Prop where
  entry : Quic.Vlen.RISCV64.Entry c
  state : c.initial = afterCall (setupState s base v 6) base 0
  value : Quic.Vlen.RISCV64.value c = v.value

def WidthExpected : Prop :=
  ∀ s base v (placement : LinuxMapping), SetupEntry s base v →
    let q := setupState s base v 6
    let pc := callPC base (0 : Fin 4)
    let target := callTarget base (0 : Fin 4)
    let staged := put q .nextPC (callResume base (0 : Fin 4))
    Sail.BitVec.access pc 0 = 0#1 → Sail.BitVec.access target 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run q = .ok true q →
    (currentlyEnabled .Ext_Zicfilp).run q = .ok false q →
    (currentlyEnabled .Ext_Zca).run staged = .ok true staged →
    InitialFetchGranules placement q pc (halfword (callOffset 0)) (halfword (callOffset 0+2)) →
    ∀ c (e : WidthPlacement s base v c),
      let bounded : v.value.toNat < 2^62 := by
        have h : (Quic.Vlen.RISCV64.value c).toNat < 2^62 := e.entry.valueBound
        rwa [e.value] at h
      ∃ t pcs,
        (∀ i : Fin 6, (retireFetched executeSetup).run (setupState s base v i.val) =
          .ok true (setupState s base v (i.val+1))) ∧
        (retireFetched executePrologue).run q = .ok true c.initial ∧
        Quic.Vlen.RISCV64.final c = .ok (some pcs) t ∧ pcs.length = Quic.Vlen.RISCV64.fuel c ∧
        c.base = target ∧ c.target = callResume base 0 ∧ c.stack = v.frame ∧
        c.input = v.valuePointer ∧ c.output = v.frame+136 ∧
        t.regs.get? .PC = some (callResume base 0) ∧ t.regs.get? .x10 = some 0 ∧
        t.regs.get? .x2 = some v.frame ∧ t.regs.get? .x18 = some v.id ∧
        t.regs.get? .x9 = some v.value ∧ t.regs.get? .x19 = some v.capacity ∧
        t.regs.get? .x20 = some v.output ∧
        t.mem = (patchWord s c.physical (entryWidth v.value bounded)).mem

where
  entryWidth (value : Address) (h : value.toNat < 2^62) : Address :=
    (Quic.TPInt.widthWord (UInt64.ofBitVec value) h).toBitVec

end Quic.TPInt.RISCV64
