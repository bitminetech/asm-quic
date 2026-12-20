import Expected.QuicOnClientHelloSignature
import Expected.QuicOnClientHelloRISCV64Decoder
import Expected.QuicSigalgsOkRISCV64Baseline

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load)
open Quic.SigalgsOk (Access Public reference)

/-- During this leaf only the result word may change. In particular, protect
    the staged count and signature bytes, which are mutable in the caller. -/
def signatureFootprint (a : Invocation) (i : Nat) : Prop :=
  ∀ j < 8, i ≠ (a.physical (a.b.fp .linuxRV + 120) + BitVec.ofNat 64 j).toNat

def signatureState (a : Invocation) (s : RAMMachine) : Quic.SigalgsOk.RISCV64.Guest :=
  ⟨s,mapping a s,a.physical,signatureFootprint a,a.b.stage,
    a.b.fp .linuxRV + 112,a.b.fp .linuxRV + 120,a.b.fp .linuxRV⟩

def signatureReturn (_a : Invocation) (s t : RAMMachine) : Prop :=
  ∃ dest, s.regs.get? .x1 = some dest ∧
    ∃ es, Quic.SigalgsOk.RISCV64.Executes es s t ∧ t.regs.get? .PC = some dest ∧
      ∀ e ∈ es, e.pc ≠ dest

def signatureWitness (a : Invocation) (s t : RAMMachine) (es : List Access) : Prop :=
  let l := (a.calls (signatureSite .linuxRV))
  let key := Quic.SigalgsOk.RISCV64.key l (signatureState a s)
  Quic.SigalgsOk.RISCV64.Loaded l (signatureState a s) ∧
    es = Quic.SigalgsOk.RISCV64.trace key ∧ es.length ≤ 32 + 16 * key.extent ∧
    Quic.SigalgsOk.RISCV64.Executes es s t ∧
    t.regs.get? .PC = some (SigalgsOk.callReturn l) ∧
    (∀ e ∈ es, e.pc ≠ SigalgsOk.callReturn l) ∧
    ProtectedFrame (signatureFootprint a) s t ∧ t.regs.get? .x10 = some 0 ∧
    t.mem = (patchWord s (a.physical key.output) (reference key.bytes).2).mem

def signatureChildren (a : Invocation) (rest : Children RAMMachine) :=
  withSignature rest (signatureReturn a) (signatureWitness a)

end Quic.OnClientHello.RISCV64
