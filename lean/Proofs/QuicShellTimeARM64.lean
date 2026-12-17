import Proofs.QuicShellTime
import Arm64.Trusted.Syscalls.Kernel.Time
import Arm64.Trusted.Syscalls.Drivers.Random

namespace Quic.ShellTime.ARM64
open Arm64

/-- The pinned AArch64 driver chooses the timespec at the current oracle index. -/
def reading (s : State) : Quic.ShellTime.Timespec :=
  let t := s.oracle.clockGettime s.oracleIdx
  ⟨t.sec, t.nsec⟩

theorem clock (s : State) (id : (s.readReg32 Reg.x0).toNat ≤ 1)
    (grant : s.mem.canWrite (s.readReg64 Reg.x1) 16 = true) :
    execClockGettime s =
    (((s.setMem (s.mem.writeBytes (s.readReg64 Reg.x1)
      (leBytes64 (reading s).seconds ++ leBytes64 (BitVec.ofNat 64 (reading s).nanos.val)))).nextOracle).writeReg64
      Reg.x0 0#64).advancePC := by
  simp only [execClockGettime,if_neg (show ¬ (s.readReg32 Reg.x0).toNat > 7 by omega),
    grant,Bool.not_true,Bool.false_eq_true,if_false]
  rfl

def bytes (s : State) (n : Nat) : ShellClock.Bytes :=
  (List.range n).map (s.oracle.getrandom s.oracleIdx)

theorem length (s : State) (n : Nat) : (bytes s n).length = n := by simp [bytes]

def randomReply (s : State) (n : Nat) : ShellClock.Random .linux n :=
  .complete (bytes s n) (length s n)

theorem entropy (s : State) (flags : s.readReg32 Reg.x2 = 0)
    (limit : (s.readReg64 Reg.x1).toNat ≤ 32)
    (grant : s.mem.canWrite (s.readReg64 Reg.x0) (s.readReg64 Reg.x1).toNat = true) :
    execGetrandom s =
    (((s.setMem (s.mem.writeBytes (s.readReg64 Reg.x0)
      (bytes s (s.readReg64 Reg.x1).toNat))).nextOracle).writeReg64 Reg.x0
      (s.readReg64 Reg.x1)).advancePC := by
  have size : ¬ (s.readReg64 Reg.x1).toNat > MAX_RW_COUNT :=
    Nat.not_lt_of_le (Nat.le_trans limit (by decide))
  simp [execGetrandom,flags,GRND_KNOWN_MASK,GRND_NONBLOCK,GRND_RANDOM,GRND_INSECURE,
    size,grant,bytes]

end Quic.ShellTime.ARM64
