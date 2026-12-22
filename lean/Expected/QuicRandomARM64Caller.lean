import Expected.QuicRandomARM64Outcome

namespace Quic.Random.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

def CallRun (base delta : Address) (s : State) (before : List Event) (rounds : List Round) (after : List Event) (out : State) :=
  ∃ a b, Path base delta s before a ∧ before.length = 10 ∧
    (model base delta s).Runs a rounds b ∧ rounds.length = (size s+31)/32 ∧
    Path base delta b after out ∧ after.length = 9 ∧
    out.pc = reg s 30 ∧ out.status = .Running ∧ out.sp = s.sp ∧
    (∀ i : Fin 11, reg out (BitVec.ofNat 5 (19+i.val)) = reg s (BitVec.ofNat 5 (19+i.val))) ∧
    Quic.StreamAdvance.ARM64.MemoryFrame (fun _ => True) s.mem out.mem ∧
    Effect s.mem.read8 out.mem.read8 s.mem.read64 out.mem.read64 (key s) (dst s) (size s) ∧
    (∀ p, clearAt s p → out.mem.cells p = s.mem.cells p)

def Calls (base delta : Address) :=
  ∀ s t, Entry base delta s → Entry base delta t → Public s t →
    ∃ before body after u v, CallRun base delta s before body after u ∧ CallRun base delta t before body after v

end Quic.Random.ARM64
