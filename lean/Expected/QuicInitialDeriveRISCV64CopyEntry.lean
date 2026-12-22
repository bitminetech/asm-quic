import Expected.QuicInitialDeriveRISCV64Entry
import Expected.QuicCopyRISCV64Loop

noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false


def copyInput (base : Address) (s t : RAMMachine) (src : Address) (k : Nat) :
    Quic.Copy.RISCV64.EntryInput :=
  ⟨copyPC base,offset (stack s) k,src,offset (stack s) 400,t⟩

def CopySite (p : Placement) (base : Address) (s : RAMMachine) (src : Address) (k n ret : Nat) :=
  (src = base+3872 ∧ k = 136 ∧ n = 20 ∧ ret = 82) ∨
  (src = cid s+8 ∧ k = 184 ∧ n = count p s ∧ ret = 172)

def CopyResources (p : Placement) (base : Address) (s : RAMMachine) :=
  ∀ t src k n ret, CopySite p base s src k n ret → Frame s t (writes p s) →
    Native.Initialized t → stackPointer t = stack s →
    t.regs.get? .PC = some (copyPC base) → t.regs.get? .x1 = some (offset base ret) →
    t.regs.get? .x10 = some (offset (stack s) k) → t.regs.get? .x11 = some src →
    t.regs.get? .x12 = some (offset (stack s) 400) →
    mappedBytes (view p t) (offset (stack s) 400) 8 = BitVec.ofNat 64 n →
    let q := copyInput base s t src k
    Quic.Copy.RISCV64.EntryReady q (view p t) ∧
    Quic.Copy.RISCV64.LoopGrants (view p t) p.physical (q.start (view p t) p.physical) q.eight (offset base ret) ∧
    Quic.Copy.RISCV64.DestinationPlacement q (view p t) p.physical

end Quic.InitialDerive.RISCV64
