import Expected.QuicFinishedMacRISCV64Entry
import Expected.QuicDeriveSecretRISCV64Api
import Expected.QuicMessageHashRISCV64Outcome
import Expected.QuicCopyRISCV64Loop

noncomputable section
namespace Quic.FinishedMac.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



def copyInput (base : Address) (s t : RAMMachine) : Quic.Copy.RISCV64.EntryInput :=
  ⟨copyPC base,offset (stack s) 192,tls s+616,offset (stack s) 384,t⟩

structure Grants (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  expand : ∀ t, Frame s t (writes p s) → stackPointer t = stack s →
    Quic.ExpandLabel.RISCV64.pointers t = expandArgs (pointers base s) →
    Quic.ExpandLabel.RISCV64.Resources p (expandPC base) t perm
  hash : ∀ t, Frame s t (writes p s) → Outside (bottom s) 1920 (view p s).byteAt (view p t).byteAt →
    t.regs.get? .PC = some (hashPC base) → stackPointer t = stack s →
    tlsPointer t = tls s → t.regs.get? .x1 = some (offset base 94) →
    Native.Initialized t → Native.Entry p (hashPC base) t perm
  copy : ∀ t, Frame s t (writes p s) → stackPointer t = stack s →
    t.regs.get? .PC = some (copyPC base) → t.regs.get? .x1 = some (offset base 124) →
    t.regs.get? .x10 = some (offset (stack s) 192) → t.regs.get? .x11 = some (tls s+616) →
    t.regs.get? .x12 = some (offset (stack s) 384) →
    mappedBytes (view p t) (offset (stack s) 384) 8 = 32 →
    let q := copyInput base s t
    Quic.Copy.RISCV64.EntryReady q (view p t) ∧
    Quic.Copy.RISCV64.LoopGrants (view p t) p.physical (q.start (view p t) p.physical) q.eight (offset base 124) ∧
    Quic.Copy.RISCV64.DestinationPlacement q (view p t) p.physical

end Quic.FinishedMac.RISCV64
