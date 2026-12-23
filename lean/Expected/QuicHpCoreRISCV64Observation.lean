import Expected.QuicTlsHashRISCV64Execution
import Models.AsmCrypto.RISCV64SailDecodeAES
import Proofs.AsmCrypto.AES128CTR.RISCV64Linked

noncomputable section
namespace Quic.HpCore.RISCV64.Linux
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM
open Quic.TlsHash.RISCV64.Native
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Quic.TlsHash.RISCV64 (view)
open Crypto.AES128CTR.RISCV64
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Keccak256 (byteLength DecodedBytes decodeSequence instructionAt)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
variable {q : Scope} {m : Machine} {s : CPU}


/-- One event group per actual Sail instruction, with the addresses
    evaluated against its pre-retirement registers. -/
inductive Observation (m out : Machine) : List Access → Prop
  | issue {s : CPU} {i : Op} (regs : RegistersAgree m s)
      (fetch : ∃ bits, (Quic.RVPlatform.fetch ()).run m = .ok bits m ∧ width bits = i.width)
      (retired : ∃ ast, stepScalar.run m = .ok (some ast) out ∧
        aesInstruction (i.width,ast) = some i) : Observation m out (i.accesses s)

inductive Run : Machine → List (List Access) → Machine → Prop
  | nil (m) : Run m [] m
  | cons {m next out trace tail} (head : Observation m next trace) (rest : Run next tail out) :
      Run m (trace :: tail) out

def CodeFetch (q : Scope) (base : Addr) : Prop :=
  ∀ m, q.live m → ∀ r : CtrRoutine, ∀ i n : Nat, (n = 2 ∨ n = 4) → i+n ≤ byteLength r.bytes + 2 →
    (r.address base + BitVec.ofNat 64 i).toNat % n = 0 →
    OrdinaryRead (view q.mapping m) m (r.address base + BitVec.ofNat 64 i) n (.InstructionFetch ())

end Quic.HpCore.RISCV64.Linux
