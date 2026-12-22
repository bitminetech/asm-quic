import Expected.QuicTlsHashRISCV64Execution
import Models.AsmCrypto.RISCV64SailDecodeHMAC

noncomputable section
namespace Quic.HkdfExtract.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.TlsHash.RISCV64.Native
open Crypto.RISCV64 Crypto.RISCV64.SailPort
local notation "Hop" => Crypto.HMACSHA256.RISCV64.Op

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {q : Scope} {m : Machine} {s : CPU}

/-- A linked call can retire a SHA instruction or an instruction of a
local HMAC or HKDF routine. Both projections use the instruction actually
retired by Sail. The operands come from the register file before retirement. -/
def operands (i : Hop) (s : CPU) : List Access :=
  .fetch s.pc i.width :: match i with
    | .scalar ref => ref.op.accesses s
    | _ => []

inductive Observation (m out : Machine) : List Access → Prop
  | sha {s i} (h : RetiredStep m out i s) : Observation m out (i.observations s)
  | localOp {s : CPU} {i : Hop} (regs : RegistersAgree m s)
      (fetch : ∃ bits, (Quic.RVPlatform.fetch ()).run m = .ok bits m ∧ width bits = i.width)
      (retired : ∃ ast, stepScalar.run m = .ok (some ast) out ∧
        hmacInstruction (i.width,ast) = some i) : Observation m out (operands i s)

inductive Run : Machine → List (List Access) → Machine → Prop
  | nil (m) : Run m [] m
  | cons {m next out trace tail} (head : Observation m next trace) (rest : Run next tail out) :
      Run m (trace :: tail) out

end Quic.HkdfExtract.RISCV64
