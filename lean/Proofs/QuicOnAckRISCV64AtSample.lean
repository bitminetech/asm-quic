import Expected.QuicOnAckRISCV64AtSample
import Proofs.QuicOnAckRISCV64PrepareSample
import Proofs.QuicOnAckRISCV64SampleStop
import Proofs.QuicOnAckSampleLink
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

variable {slots : List (Nat × Address)} {v w : Address} {q : Request}

open Quic.Baseline (Region)
structure AtSample (a : Invocation) (m : Bytes) (slots : List (Nat × Address)) (v w : Address)
    (s : RAMMachine) : Prop extends Launched a m (sampleSlots .linuxRV v w slots) .sample s where
  args : SampleRegs a s

theorem enterSample (e : Loaded l a) (z : SampleImage a) (h : Active l a q s (callOffset .sample))
    (bank : Installed .linuxRV a.b m (bytes a s) (sampleSlots .linuxRV v w slots))
    (args : SampleRegs a s) :
    let t := callStep l.actualEntry (callOffset .sample) (a.b.child Call.sample.kind) s
    Path engine .linuxRV a.b [callEvent a.b .sample] s t ∧ AtSample a m slots v w t := by
  intro t
  have can : (a.b.child Call.sample.kind).toNat % 4 = 0 := by
    exact z.aligned
  have start := launch .sample e h bank can
  exact ⟨start.1,start.2,⟨args.conn.callKeep (by decide),args.latest.callKeep (by decide),args.delay.callKeep (by decide),args.now.callKeep (by decide)⟩⟩

open Quic.StreamFree.Registered (readsImage)

theorem AtSample.linked (h : AtSample a m slots v w s) (e : Loaded l a) :
    RTTSample.Registered.LinkedCall .linuxRV (a.calls (Call.sample.index .linuxRV)) (mappedRead a.physical s) a.b.connection := by
  have im : readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
    intro i hi
    have hit := e.geometry.site (d := i) hi
    have fixed := h.frame.platform.ram _ (e.protectedCode _ (.inl hit))
    rw [← e.wrapper i hi]
    unfold mappedRead
    erw [fixed];rfl
  exact sampleLinked e.geometry e.incoming.1 e.located e.link im

end Quic.OnAck.RISCV64
