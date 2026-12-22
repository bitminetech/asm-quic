import Models.AsmCrypto.HKDFSHA256Image
import Models.AsmCrypto.ARM64Observation

namespace Crypto.HMACSHA256.ARM64

def programAt (routine : Routine) (base : BitVec 64) : Arm64.Program :=
  { Arm64.Program.ofSvc Arm64.noSyscalls with
    base := base
    code := routine.image.toList.map UInt8.toBitVec }

def routineAddress (base : BitVec 64) (routine : Routine) : BitVec 64 := base + BitVec.ofInt 64 routine.offset
def shaAddress (base : BitVec 64) : BitVec 64 := base + BitVec.ofInt 64 sha256Offset

def localBodies : List Routine :=
  [entry, key, finish, Crypto.HKDFSHA256.ARM64.extract, Crypto.HKDFSHA256.ARM64.expand]

end Crypto.HMACSHA256.ARM64
