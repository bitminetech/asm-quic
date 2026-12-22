import Expected.QuicStreamAdvanceARM64Memory
import Expected.QuicOnFinARM64Entry

namespace Quic.OnFin.ARM64
open Arm64 Quic.Baseline

def Exit (base : Address) (s t : State) : Prop :=
  t.sp = s.sp ∧ t.pc = reg s 30 ∧ t.status = .Running ∧
  reg t 0 = status (pointers base s) (count s) s.mem.read8 ∧
  (∀ r : Fin 11, reg t (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
  Quic.FinishedMac.Outside (bottom s) 1968 s.mem.read8 t.mem.read8 ∧
  Quic.StreamAdvance.ARM64.MemoryFrame (fun _ => True) s.mem t.mem ∧
  (∀ a, free s a → t.mem.cells a = s.mem.cells a)

end Quic.OnFin.ARM64
