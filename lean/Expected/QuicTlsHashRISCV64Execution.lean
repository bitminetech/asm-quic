import Expected.QuicTlsHashRISCV64Platform
import Models.AsmCrypto.RISCV64SailDecode

noncomputable section
namespace Quic.TlsHash.RISCV64.Native
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort

def width : FetchResult → Nat
  | .F_RVC _ => 2
  | .F_Base _ => 4
  | _ => 0

structure RetiredStep (m out : Machine) (i : Instruction) (s : CPU) : Prop where
  registers : RegistersAgree m s
  fetched : ∃ bits, (Quic.RVPlatform.fetch ()).run m = .ok bits m ∧ width bits = i.bytes
  retired : ∃ ast, stepScalar.run m = .ok (some ast) out ∧ scalarOp ast = some i.op

/-- Every event comes from the fetched width and the current integer operands.
The last instruction is the first retired return. -/
inductive FirstReturn : Machine → Nat → List Access → Machine → Prop
  | last {m out i s} (step : RetiredStep m out i s) (ret : i.op = .ret) :
      FirstReturn m 1 (i.observations s) out
  | more {m next out i s n tail} (step : RetiredStep m next i s) (continues : i.op ≠ .ret)
      (rest : FirstReturn next n tail out) :
      FirstReturn m (n+1) (i.observations s ++ tail) out

end Quic.TlsHash.RISCV64.Native
