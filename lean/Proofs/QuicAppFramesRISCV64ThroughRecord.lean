import Proofs.QuicAppFramesRISCV64RecordSetup
import Proofs.QuicAppFramesRISCV64RecordBack
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {m : Bytes} {c : Recorded} {count : UInt64} {t : RAMMachine}

variable {n : Nat}

noncomputable def recordPath (α : Type) (b : Buffers) (c : Recorded) (count : UInt64) :
    List (Observation (Sum MayElicit.Contract.Observations (Sum PutLog (Sum RecordLog α)))) :=
  (refSetupLog b c).map Observation.step ++
    ([.step (callEvent b (recordCall c))] ++
      [.nested .record (.inr (.inr (.inl (recordLog b count))))])

theorem recordCost {α : Type} (charge : α → Nat) (b : Buffers) (c : Recorded) (count : UInt64) :
    cost (gateCharge (varintCharge (recordCharge charge))) (recordPath α b c count) ≤ 26 := by
  cases c <;> exact Nat.le_of_ble_eq_true rfl

theorem throughRecord (e : Loaded l a) (z : RecordImage a) (put : PutImage a) (ring : Load .linuxRV)
    (rest : Children RAMMachine) (h : Active l a s (refStart c) n)
    (bank : Prepared a m s c.control)
    (data : RecordData a.b m count) :
    ∃ t m', Route engine .linuxRV a.b (gateChildren a ring (varintChildren a put (recordChildren a rest)))
        (recordPath rest.Log a.b c count) s t ∧
      Active l a t (afterRecord c) n ∧ Appended a.b c.control count m m' ∧ RecordOnly a.b m m' ∧
      Installed .linuxRV a.b m' (bytes a t) (controlSlots a) := by
  obtain ⟨v,setup,ready,scope⟩ := setupRecord e c h bank
  obtain ⟨step,grant⟩ := enterRecord e z ready
  let t := AddRef.RISCV64.returned (recordArgs a (callStep l.actualEntry
    (callOffset (recordCall c)) (a.b.child (recordCall c).kind) v))
  obtain ⟨run,cert,unique⟩ := grant.run e z data rest
  obtain ⟨write,frame⟩ := grant.effect e z data run
  obtain ⟨m',effect,keep,slots⟩ := grant.controls.appendRecord e.geometry write frame
  have present : used .linuxRV .record := by unfold used;decide +kernel
  refine ⟨t,m',?_,ready.back e z data grant,effect,keep,slots⟩
  exact .append (.block setup scope) (.append (.block step (callScope e (recordCall c)))
    (.call .record present grant.pc run cert unique))

end Quic.AppFrames.RISCV64
