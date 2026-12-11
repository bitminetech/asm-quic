import Expected.QuicTPIntRISCV64WriterSetup
import Requirements.QuicVputRISCV64

noncomputable section
namespace Quic.TPInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def writerCallIndex (stage : Fin 3) : Fin 4 :=
  ⟨stage.val+1,by have := stage.isLt; omega⟩

structure WriterPlacement (s : RAMMachine) (base : Address) (stage : Fin 3) (v : WriterSetupData)
    (c : Quic.Vput.RISCV64.EntryContext) : Prop where
  entry : Quic.Vput.RISCV64.Entry c
  state : c.initial = afterCall (writerState s base stage v 7) base (writerCallIndex stage)
  value : Quic.Vput.RISCV64.value c = v.value
  capacity : Quic.Vput.RISCV64.available c = 8

def WriterCallExpected : Prop :=
  ∀ s base stage v (mapping : LinuxMapping), WriterSetupEntry s base stage v →
    let q := writerState s base stage v 7
    let i := writerCallIndex stage
    let pc := callPC base i
    let target := callTarget base i
    let staged := put q .nextPC (callResume base i)
    Sail.BitVec.access pc 0 = 0#1 → Sail.BitVec.access target 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run q = .ok true q →
    (currentlyEnabled .Ext_Zicfilp).run q = .ok false q →
    (currentlyEnabled .Ext_Zca).run staged = .ok true staged →
    InitialFetchGranules mapping q pc (halfword (callOffset i)) (halfword (callOffset i+2)) →
    ∀ c (e : WriterPlacement s base stage v c),
      let bounded : v.value.toNat < 2^62 := by
        have h : (Quic.Vput.RISCV64.value c).toNat < 2^62 := e.entry.valueBound
        rwa [e.value] at h
      let wire := Quic.Vput.encode (UInt64.ofBitVec v.value) bounded
      ∃ t trace,
        (∀ k : Fin 7, (retireFetched executeWriterSetup).run (writerState s base stage v k.val) =
           .ok true (writerState s base stage v (k.val+1))) ∧
        (retireFetched executePrologue).run q = .ok true c.initial ∧
        Quic.Vput.RISCV64.final c = .ok (some trace) t ∧
        c.base = target ∧ c.target = callResume base i ∧ c.stack = v.sp ∧
        c.input = v.sp+144 ∧ c.capacity = v.sp+152 ∧ c.output = v.sp+160 ∧
        t.regs.get? .PC = some (callResume base i) ∧ t.regs.get? .x10 = some 0 ∧
        (∀ j < 8, t.mem[(c.physical + BitVec.ofNat 64 j).toNat]? =
          some ((BitVec.ofNat 64 wire.length >>> (8*j)).setWidth 8)) ∧
        (∀ j (h : j < wire.length),
          t.mem[(Quic.Vput.wireAddress c.physical j).toNat]? = some wire[j].toBitVec) ∧
        (∀ p, (∀ j < 8+wire.length, p ≠ (c.physical + BitVec.ofNat 64 j).toNat) →
          t.mem[p]? = c.initial.mem[p]?) ∧
        (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x1 → r ≠ .x10 → r ≠ .x11 →
          r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → t.regs.get? r = s.regs.get? r)

end Quic.TPInt.RISCV64
