import Expected.QuicHpCoreARM64Entry
import Models.AsmCrypto.AES128CTRARM64

namespace Quic.HpCore.ARM64
open Arm64 Quic.Baseline
open Crypto.AES128CTR.ARM64
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Baseline (BorrowScope)
def staging (s : State) := s.sp-192

def Outside (s : State) (program : Program) :=
  ∀ i, i < program.code.length → stackFree s (program.base + BitVec.ofNat 64 i)

structure Grants (os : OS) (base : Address) (s : State) (scope : BorrowScope) : Prop where
  code : CtrCodeLoaded (childPC os base) s.mem
  immutable : ∀ r : CtrRoutine, Outside s (r.program (childPC os base))
  literals : CtrLiteralsLoaded (childPC os base) s.mem
  table : Outside s (literalProgram (childPC os base))
  permissions : ScopedPermissions scope s.mem
  access : ∀ c : State, c.sp = staging s → reg c 0 = reg s 0 →
    reg c 1 = staging s+80 → reg c 2 = staging s → reg c 3 = staging s+40 →
    wrapperPayloadOffset c = 24 → inputCount c = 16 → outputCapacity c = 40 →
    (∀ a, c.mem.perm a = s.mem.perm a) →
    (∀ a width, s.mem.canRead a width = true → c.mem.canRead a width = true) →
    WrapperSuccessRegions c 40 40

end Quic.HpCore.ARM64
