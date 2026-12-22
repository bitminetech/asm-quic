import Expected.QuicSendVNARM64Entry
import Expected.QuicSendVNKey

namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline
open Quic.HeapFree.Registered (Event)
open Quic.Action.Registered (InstructionEvent)

def launch (s t : State) : Quic.Action.ARM64.Input :=
  ⟨t,(data s).extent⟩

def Offered (base : Address) (s : State) (start : List Event) (child : List InstructionEvent) (u : State) :=
  ∃ t, Path base s start t ∧
    Quic.Action.ARM64.Executes (actionPC base) (base+84) child t u

def Exit (s t : State) :=
  t.sp = s.sp ∧ t.pc = reg s 30 ∧ t.status = .Running ∧
  (∀ r : Fin 11, reg t (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
  Effect s.mem.read8 t.mem.read8 s.mem.read64 t.mem.read64 (pointers s) (stackFree s)

end Quic.SendVN.ARM64
