import Expected.QuicCopyRISCV64Loop
import Expected.QuicInitialInstallRISCV64Entry
import Expected.QuicInitialKeysRISCV64Child
import Expected.QuicInitialInstallMemory
noncomputable section
namespace Quic.InitialInstall.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)


open Quic.InstallKeys (Direction)

def copyInput (base : Address) (s t : RAMMachine) (src : Address) (k : Nat) :
    Quic.Copy.RISCV64.EntryInput :=
  ⟨copyPC base,offset (conn s+344) k,src,offset (stack s) 208,t⟩

def CopySite (_p : Placement) (_base : Address) (s : RAMMachine) (src : Address) (k n ret : Nat) :=
  (src = offset (stack s) 112 ∨ src = offset (stack s) 160) ∧ n = 48 ∧
  ((k = 272 ∧ ret = 88) ∨ (k = 320 ∧ ret = 178))

def CopyResources (p : Placement) (base : Address) (s : RAMMachine) :=
  ∀ t src k n ret, CopySite p base s src k n ret → Frame s t (writes p s) →
    stackPointer t = stack s →
    t.regs.get? .PC = some (copyPC base) → t.regs.get? .x1 = some (offset base ret) →
    t.regs.get? .x10 = some (offset (conn s+344) k) → t.regs.get? .x11 = some src →
    t.regs.get? .x12 = some (offset (stack s) 208) →
    mappedBytes (view p t) (offset (stack s) 208) 8 = BitVec.ofNat 64 n →
    let q := copyInput base s t src k
    Quic.Copy.RISCV64.EntryReady q (view p t) ∧
    Quic.Copy.RISCV64.LoopGrants (view p t) p.physical (q.start (view p t) p.physical) q.eight (offset base ret) ∧
    Quic.Copy.RISCV64.DestinationPlacement q (view p t) p.physical

end Quic.InitialInstall.RISCV64
