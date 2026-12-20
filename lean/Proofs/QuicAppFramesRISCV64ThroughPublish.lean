import Proofs.QuicAppFramesRISCV64ThroughRecord
import Proofs.QuicAppFramesControlStep
import Proofs.QuicAppFramesRISCV64ThroughMark

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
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

variable {q : Quic.AppFrames.State} {c : Control}

def Scheduled (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (i : Nat)
    (q : Quic.AppFrames.State) :=
  Active l a s i q.wire.length ∧
  ∃ m : Bytes, Installed .linuxRV a.b m (bytes a s) (controlSlots a) ∧
    ControlView a.b (bytes a a.initial) m q

def controlChildren (a : Invocation) (put : PutImage a) (ring : Load .linuxRV)
    (rest : Children RAMMachine) :=
  gateChildren a ring (varintChildren a put (recordChildren a (markChildren a rest)))

abbrev ControlLog (α : Type) :=
  Sum MayElicit.Contract.Observations (Sum PutLog (Sum RecordLog (Sum MarkLog α)))

def controlCharge {α : Type} (charge : α → Nat) : ControlLog α → Nat :=
  gateCharge (varintCharge (recordCharge (markCharge charge)))

noncomputable def publishLog (α : Type) (b : Buffers) (calls : Calls .linuxRV)
    (c : Recorded) (count : UInt64) : List (Observation (ControlLog α)) :=
  recordPath (Sum MarkLog α) b c count ++ markPath α .linuxRV b calls c.control

theorem publishCost {α : Type} (charge : α → Nat) (b : Buffers) (calls : Calls .linuxRV)
    (c : Recorded) (count : UInt64) :
    cost (controlCharge charge) (publishLog α b calls c count) ≤ 33 := by
  rw [publishLog,costAppend]
  exact Nat.add_le_add (recordCost (markCharge charge) b c count)
    (markCost charge .linuxRV b calls c.control)

theorem throughPublish (e : Loaded l a) (put : PutImage a) (recImage : RecordImage a)
    (mark : MarkImage a) (ring : Load .linuxRV) (rest : Children RAMMachine)
    (c : Recorded) {m : Bytes} (act : Active l a s (refStart c) q.wire.length)
    (bank : Prepared a m s c.control)
    (view : ControlView a.b (bytes a a.initial) m q)
    (allowed : MayElicit.allowed {q.gate with needsReference := 1} = true) :
    ∃ t, Route engine .linuxRV a.b (controlChildren a put ring rest)
        (publishLog rest.Log a.b a.calls c q.gate.referenceCount) s t ∧
      Scheduled l a t (controlEnd c.control) (publishedState a.b q c.control) := by
  have g := e.geometry
  obtain ⟨v,m',run,ready,appended,keep,slots⟩ :=
    throughRecord (c := c) e recImage put ring (markChildren a rest) act bank (view.recordData g allowed)
  have value := (appended.flags g).trans view.packetFlags
  rw [show afterRecord c = beforeMarkPC c.control by cases c <;> rfl] at ready
  obtain ⟨t,u,last,done,written,flags,final⟩ :=
    throughMark (c := c.control) e mark put ring rest ready slots value
  have effect := publishPacket (s := q) (c := c.control) (t := m')
    (by rw [if_neg (by cases c <;> decide)];exact appended) view.used g view.packet keep written flags
  rw [show afterMark c.control = controlEnd c.control by cases c <;> rfl] at done
  exact ⟨t,.append run last,done,u,final,view.publish g effect⟩

theorem throughResponse (e : Loaded l a) (put : PutImage a) (mark : MarkImage a)
    (ring : Load .linuxRV) (rest : Children RAMMachine)
    (h : Scheduled l a s (beforeMarkPC .response) q) :
    ∃ t, Route engine .linuxRV a.b (controlChildren a put ring rest)
        (markPath rest.Log .linuxRV a.b a.calls .response) s t ∧
      Scheduled l a t (controlEnd .response) (publishedState a.b q .response) := by
  obtain ⟨act,m,bank,view⟩ := h
  have g := e.geometry
  obtain ⟨t,u,last,done,written,flags,final⟩ :=
    throughMark (c := .response) e mark put ring rest act bank view.packetFlags
  have effect := publishPacket (s := q) (c := .response) (t := m) (by simp)
    view.used g view.packet (fun _ _ => rfl) written flags
  exact ⟨t,last,done,u,final,view.publish g effect⟩

end Quic.AppFrames.RISCV64
