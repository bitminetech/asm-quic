import Proofs.QuicOnAckRISCV64PrepareTidy
import Expected.QuicOnAckRISCV64TidyEnv

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {origin : RAMMachine}
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {slots : List (Nat × Address)} {t : RAMMachine}

structure TidyStart (a : Invocation) (r : Ring) (n : Nat) (m : Bytes)
    (slots : List (Nat × Address)) (s : RAMMachine) : Prop extends Launched (origin := s) a m slots .tidy s where
  metadata : s.regs.get? .x10 = some (a.b.connection+2200)
  records : s.regs.get? .x11 = some (recordBase a.b r)
  shape : RingView a.b m r n
  headValid : r.head < r.capacity

variable {q : Request}

theorem enterTidy (e : Loaded l a) (z : TidyEnv a) (h : Active (origin := origin) l a q s (callOffset .tidy))
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (args : TidyRegs a r s) (shape : RingView a.b m r n) (headValid : r.head < r.capacity) :
    let t := callStep l.actualEntry (callOffset .tidy) (a.b.child Call.tidy.kind) s
    Path engine .linuxRV a.b [callEvent a.b .tidy] s t ∧ TidyStart a r n m slots t := by
  intro t
  have can : (a.b.child Call.tidy.kind).toNat % 4 = 0 := by
    exact z.aligned
  have start := launch .tidy e h bank can
  have f := start.2.frame
  exact ⟨start.1,⟨⟨f.regs,f.ram,f.retains,fun _ _ prior => prior⟩,
    start.2.bank,start.2.pc,start.2.sp,start.2.link⟩,
    args.metadata.callKeep (by decide),args.records.callKeep (by decide),shape,headValid⟩

end Quic.OnAck.RISCV64
