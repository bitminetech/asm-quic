import Proofs.AsmCrypto.HMACSHA256.ARM64Code
import Proofs.AsmCrypto.ARM64.ImportedFetchBinding
import Proofs.AsmCrypto.HMACSHA256.LinkedExecution

namespace Crypto.HMACSHA256

namespace ARM64

theorem fetch_at (routine : Routine) (base : Address) (s : Arm64.State) (off : Nat)
    (ins : Arm64.Instr) (loaded : (programAt routine base).CodeLoaded s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 off) (addressable : off < 2 ^ 64)
    (decoded : decodeAt routine off = some ins) :
    (programAt routine base).fetchMem s.mem s.pc = some ins := by
  apply Crypto.ARM64.Imported.loaded_fetch_of_fetch loaded
  have delta : (s.pc - base).toNat = off := by
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt addressable]
  simpa [Arm64.Program.fetch, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    Arm64.Program.ofSvc, programAt, decodeAt, delta] using decoded

theorem step_at (routine : Routine) (base : Address) (s : Arm64.State) (off : Nat)
    (ins : Arm64.Instr) (loaded : (programAt routine base).CodeLoaded s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 off) (addressable : off < 2 ^ 64)
    (decoded : decodeAt routine off = some ins) (running : s.status = .Running) :
    Arm64.Step (programAt routine base) s ((programAt routine base).evalInst ins s) :=
  Arm64.Step.exec running (fetch_at routine base s off ins loaded pc addressable decoded)

end ARM64

end Crypto.HMACSHA256
