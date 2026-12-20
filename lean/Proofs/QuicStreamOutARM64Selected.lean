import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64WriterSites

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}

def dataSlots (a : Invocation os) := (controlSlots a).tail

def stagedSlots (a : Invocation os) (_tag : Address) :=
  dataSlots a

theorem stagedSafe (a : Invocation os) (tag : Address) :
    SavedAcrossWriter os.profile (stagedSlots a tag) := by
  intro d w mem
  simp [stagedSlots,dataSlots,controlSlots,saved] at mem
  have : bodyStart os.profile = 0 := by cases os <;> rfl
  rw [this]
  omega

structure Selected (a : Invocation os) (m : Bytes) (q : Quic.StreamOut.State)
    (job : Transfer) (sel : Selector) (s : Arm64.State) : Prop where
  active : Active a s 1076 q.wire.length
  bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)
  offset : reg s 0 = (BitVec.ofNat 64 job.offset)
  fin : reg s 1 = (finWord job.fin)
  count : reg s 2 = (BitVec.ofNat 64 job.count)
  tag : reg s 24 = sel.word

structure BeforeWriter (a : Invocation os) (m : Bytes) (q : Quic.StreamOut.State)
    (job : Transfer) (sel : Selector) (tag : Address) (s : Arm64.State) : Prop where
  active : Active a s (callOffset .data) q.wire.length
  bank : Installed os.profile a.b m (bytes s.mem) (requestWords os.profile a.b q job ++ stagedSlots a tag)
  arena : reg s 0 = (a.b.arena)
  stream : reg s 1 = (a.b.stream)
  request : reg s 2 = (localPtr os.profile a.b 0)
  packet : reg s 3 = (a.b.packet)
  output : reg s 4 = (alignedOutput a.b q.wire.length)
  report : reg s 5 = (localPtr os.profile a.b 64)
  tagValue : reg s 24 = sel.word

end Quic.StreamOut.ARM64
