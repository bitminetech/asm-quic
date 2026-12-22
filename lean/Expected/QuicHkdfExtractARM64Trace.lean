import Models.AsmCrypto.ARM64HMACSHA256

namespace Quic.HkdfExtract.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.ARM64

inductive Image (base : BitVec 64) : Program → Prop where
  | hash : Image base (program (shaAddress base))
  | body {r : Routine} (member : r ∈ localBodies) : Image base (programAt r (routineAddress base r))

inductive Run (base : BitVec 64) : State → List InstructionObservation → State → Prop where
  | nil (s) (live : s.status = .Running) : Run base s [] s
  | step {p : Program} {i : Instr} {s out : State} {tail}
      (image : Image base p) (live : s.status = .Running)
      (exec : s.mem.canExec s.pc 4 = true) (fetched : p.fetchMem s.mem s.pc = some i)
      (rights : ∀ a ∈ dataAccesses i s, if a.write then s.mem.canWrite a.address a.bytes = true
        else s.mem.canRead a.address a.bytes = true)
      (rest : Run base (execInstWithSvc noSyscalls i s) tail out) :
      Run base s (instructionObservation i s :: tail) out

end Quic.HkdfExtract.ARM64
