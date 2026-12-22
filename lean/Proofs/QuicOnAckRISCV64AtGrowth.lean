import Expected.QuicOnAckRISCV64AtGrowth
import Proofs.QuicOnAckRISCV64PrepareGrowth
import Proofs.QuicOnAckRISCV64GrowthUnique
import Proofs.QuicOnAckGrowthLink
import Proofs.QuicOnAckRISCV64Launch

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

variable {slots : List (Nat × Address)} {row : Receipt} {q : Request}

open Quic.Baseline (Region)
variable {origin : RAMMachine}

structure AtGrowth (a : Invocation) (m : Bytes) (slots : List (Nat × Address)) (row : Receipt)
    (s : RAMMachine) (origin : RAMMachine := a.initial) : Prop extends Launched (origin := origin) a m (growthSlots .linuxRV row slots) .grow s where
  args : GrowthRegs a s

theorem enterGrowth (e : Loaded l a) (z : GrowthImage a) (h : Active (origin := origin) l a q s (callOffset .grow))
    (bank : Installed .linuxRV a.b m (bytes a s) (growthSlots .linuxRV row slots))
    (args : GrowthRegs a s) :
    let t := callStep l.actualEntry (callOffset .grow) (a.b.child Call.grow.kind) s
    Path engine .linuxRV a.b [callEvent a.b .grow] s t ∧ AtGrowth (origin := origin) a m slots row t := by
  intro t
  have can : (a.b.child Call.grow.kind).toNat % 4 = 0 := by
    exact z.aligned
  have start := launch .grow e h bank can
  exact ⟨start.1,start.2,⟨args.conn.callKeep (by decide),args.sent.callKeep (by decide),args.size.callKeep (by decide),args.flag.callKeep (by decide)⟩⟩

open Quic.StreamFree.Registered (readsImage)

theorem AtGrowth.linked (h : AtGrowth (origin := origin) a m slots row s) (e : Loaded l a) :
    CCAckedRFC.Registered.LinkedCall .linuxRV (a.calls (Call.grow.index .linuxRV)) (mappedRead a.physical s) (growthPtr a.b) := by
  have im : readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
    intro i hi
    have hit := e.geometry.site (d := i) hi
    have fixed := h.frame.platform.ram _ (e.protectedCode _ (.inl hit))
    rw [← e.wrapper i hi]
    unfold mappedRead
    erw [fixed];rfl
  exact growthLinked e.geometry e.incoming.1 e.located e.link im

end Quic.OnAck.RISCV64
