import Expected.QuicHpMaskARM64Setup

namespace Quic.HpMask.ARM64
open Arm64

def stagedPrefix (s : State) (i : Nat) : State :=
  (setupInstructions.take i).foldl (fun t instr => execInstWithSvc noSyscalls instr t) s

/-- Executable code mappings for the staging region. The address is the fixed
  instruction position, while memory is taken after the earlier stores. -/
def SetupFetchReady (profile : Profile) (s : State) : Prop :=
  ∀ i : Fin 27,
    let addr := s.pc + BitVec.ofNat 64 (4 * i.val)
    let mem := (stagedPrefix s i.val).mem
    addr.toNat % 4 = 0 ∧ mem.canExec addr 4 = true ∧
      mem.read32 addr = (words profile)[i.val]'(by cases profile <;> exact Nat.lt_trans i.isLt (by decide))

def SetupReplayExpected : Prop :=
  ∀ profile base s, s.status = .Running → SetupReady s → SetupFetchReady profile s →
    Steps (program profile base) s (setup s)

end Quic.HpMask.ARM64
