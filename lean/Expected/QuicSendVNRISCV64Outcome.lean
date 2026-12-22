import Expected.QuicSendVNRISCV64Entry
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


def launch (p : Placement) (base : Address) (s t : RAMMachine) : Quic.Action.RISCV64.Guest :=
  ⟨t,p.physical,p.readable,p.executable,protectedByte p base s,(data p s).extent⟩

def Offered (p : Placement) (base : Address) (s : RAMMachine) (start : List Event)
    (child : List Quic.Action.Registered.InstructionEvent) (u : RAMMachine) :=
  ∃ t, Path base s start t ∧
    Quic.Action.RISCV64.Executes (base+68) child (launch p base s t).machine u

def Exit (p : Placement) (s t : RAMMachine) :=
  t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
  (∀ i < 13, savedGpr t i = savedGpr s i) ∧ Frame s t (writes p s) ∧
  Effect (view p s).byteAt (view p t).byteAt (rd p s) (rd p t) (pointers s) (stackFree s)

end Quic.SendVN.RISCV64
