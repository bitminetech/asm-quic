import Expected.QuicHpMaskARM64Return

namespace Quic.HpMask.ARM64
open Arm64

def RestoreLoaded (profile : Profile) (s : State) : Prop :=
  ∀ i : Fin 8,
    let addr := s.pc + BitVec.ofNat 64 (4 * i.val)
    addr.toNat % 4 = 0 ∧ s.mem.canExec addr 4 = true ∧
      s.mem.read32 addr = ((words profile).drop 31)[i.val]'(by cases profile <;> exact i.isLt)

def RestoreReplayExpected : Prop :=
  ∀ profile base s, s.status = .Running → RestoreReady s → RestoreLoaded profile s →
    Steps (program profile base) s (restore s)

end Quic.HpMask.ARM64
