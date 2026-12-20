import Proofs.QuicAppFramesARM64ThroughRecord
import Proofs.QuicAppFramesControlStep
import Proofs.QuicAppFramesARM64ThroughMark

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.AppFrames.State} {c : Control}

def Scheduled (a : Invocation os) (s : Arm64.State) (i : Nat)
    (q : Quic.AppFrames.State) :=
  Active a s i q.wire.length ∧
  ∃ m : Bytes, Installed os.profile a.b m (bytes s.mem) (controlSlots a) ∧
    ControlView a.b (bytes a.initial.mem) m q

def controlChildren (a : Invocation os) (ring : Load os.profile)
    (rest : Children Arm64.State) :=
  gateChildren a ring (varintChildren a (recordChildren a (markChildren a rest)))

abbrev ControlLog (α : Type) :=
  Sum MayElicit.Contract.Observations (Sum PutLog (Sum RecordLog (Sum MarkLog α)))

def controlCharge {α : Type} (charge : α → Nat) : ControlLog α → Nat :=
  gateCharge (varintCharge (recordCharge (markCharge charge)))

noncomputable def publishLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p)
    (c : Recorded) (count : UInt64) : List (Observation (ControlLog α)) :=
  recordPath (Sum MarkLog α) p b c count ++ markPath α p b calls c.control

theorem publishCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (calls : Calls p)
    (c : Recorded) (count : UInt64) :
    cost (controlCharge charge) (publishLog α p b calls c count) ≤ 33 := by
  rw [publishLog,costAppend]
  exact Nat.add_le_add (recordCost (markCharge charge) p b c count)
    (markCost charge p b calls c.control)

theorem throughPublish (e : Loaded l a) (recImage : RecordImage a)
    (mark : MarkImage a) (ring : Load os.profile) (rest : Children Arm64.State)
    (c : Recorded) {m : Bytes} (act : Active a s (refStart c) q.wire.length)
    (bank : Prepared a m s c.control)
    (view : ControlView a.b (bytes a.initial.mem) m q)
    (allowed : MayElicit.allowed {q.gate with needsReference := 1} = true) :
    ∃ t, Route engine os.profile a.b (controlChildren a ring rest)
        (publishLog rest.Log os.profile a.b a.calls c q.gate.referenceCount) s t ∧
      Scheduled a t (controlEnd c.control) (publishedState a.b q c.control) := by
  have g := e.geometry
  obtain ⟨v,m',run,ready,appended,keep,slots⟩ :=
    throughRecord (c := c) e recImage ring (markChildren a rest) act bank (view.recordData g allowed)
  have value := (appended.flags g).trans view.packetFlags
  rw [show afterRecord c = beforeMarkPC c.control by cases c <;> rfl] at ready
  obtain ⟨t,u,last,done,written,flags,final⟩ :=
    throughMark (c := c.control) e mark ring rest ready slots value
  have effect := publishPacket (s := q) (c := c.control) (t := m')
    (by rw [if_neg (by cases c <;> decide)];exact appended) view.used g view.packet keep written flags
  rw [show afterMark c.control = controlEnd c.control by cases c <;> rfl] at done
  exact ⟨t,.append run last,done,u,final,view.publish g effect⟩

theorem throughResponse (e : Loaded l a) (mark : MarkImage a)
    (ring : Load os.profile) (rest : Children Arm64.State)
    (h : Scheduled a s (beforeMarkPC .response) q) :
    ∃ t, Route engine os.profile a.b (controlChildren a ring rest)
        (markPath rest.Log os.profile a.b a.calls .response) s t ∧
      Scheduled a t (controlEnd .response) (publishedState a.b q .response) := by
  obtain ⟨act,m,bank,view⟩ := h
  have g := e.geometry
  obtain ⟨t,u,last,done,written,flags,final⟩ :=
    throughMark (c := .response) e mark ring rest act bank view.packetFlags
  have effect := publishPacket (s := q) (c := .response) (t := m) (by simp)
    view.used g view.packet (fun _ _ => rfl) written flags
  exact ⟨t,last,done,u,final,view.publish g effect⟩

end Quic.AppFrames.ARM64
