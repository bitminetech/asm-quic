import Proofs.QuicPacketBuildARM64Staging

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite)

def saveTokenLog (b : Buffers) : List Event :=
  [⟨b.entry+256,4,[]⟩]

theorem saveTokenScope (e : Loaded l a) : Scoped os.profile a.b (saveTokenLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 256)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def tokenSlots (a : Invocation os) := kept a

theorem tokenRoom (a : Invocation os) : putRoom os.profile (tokenSlots a) := by
  cases os <;> simp [putRoom,tokenSlots,kept,dataSlots,saved,bodyStart,Quic.HeapAlloc.ARM64.OS.profile] <;> omega

structure SavedToken (a : Invocation os) (s : Arm64.State) : Prop where
  active : Active a s 260 a.b.cursor
  placed : Prefix os.profile a.b (bytes a.initial.mem) (bytes s.mem) (tokenSlots a)
    (longBytes a.b (bytes a.initial.mem))
  dst : reg s 0 = (longCursor a.b)
  num : reg s 1 = (VarField.retry.number a.b).toBitVec
  sprec : reg s 26 = a.b.sprec
  token : reg s 25 = (BitVec.ofNat 64 (retryCount a.b))

theorem saveToken (e : Loaded l a) (c : Positioned a s 256)
    (ok : retryCount a.b ≤ retryBudget a.b)
    (count : reg s 1 = (BitVec.ofNat 64 (retryCount a.b)))
    (dst : reg s 0 = (longCursor a.b)) :
    ∃ t, Path engine os.profile a.b (saveTokenLog a.b) s t ∧ SavedToken a t := by
  have g := e.geometry
  have h := c.active
  have num : reg s 1 = (VarField.retry.number a.b).toBitVec := by
    rw [VarField.exactNumber ok]
    exact count
  have run := at_inst256 e h.frame h.live h.pc
  refine ⟨_,run,⟨h.frame,?_,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,
    c.placed,dst,num,c.sprec,count⟩
  change s.pc+4 = _
  rw [h.pc,BitVec.add_assoc];rfl

def encodedSlots (a : Invocation os) := putSaved os.profile (longCursor a.b) (tokenSlots a)

structure SizeReady (a : Invocation os) (t : Arm64.State) : Prop where
  active : Active a t 292 a.b.cursor
  placed : Prefix os.profile a.b (bytes a.initial.mem) (bytes t.mem) (encodedSlots a)
    (longBytes a.b (bytes a.initial.mem))
  current : Encoded os.profile a.b .retry (bytes t.mem)
  zero : reg t 0 = 0
  sprec : reg t 26 = a.b.sprec
  token : reg t 25 = (BitVec.ofNat 64 (retryCount a.b))

noncomputable def encodeLog (α : Type) (a : Invocation os) :=
  (stageRetryLog os.profile a.b).map Observation.step ++ fieldLog α os.profile a.b a.calls .retry

theorem encodeToken (e : Loaded l a) (z : PutImage a) (rest : Children Arm64.State)
    (c : SavedToken a s) :
    ∃ t, Route engine os.profile a.b (varintChildren a rest) (encodeLog rest.Log a) s t ∧
      SizeReady a t := by
  obtain ⟨m,put,bank⟩ := c.placed.written
  obtain ⟨u,path,step⟩ := stageRetry e c.active bank (tokenRoom a) c.dst c.sprec c.token c.num
  obtain ⟨t,ran,post⟩ := throughPut e z rest step
  exact ⟨t,Route.append (.block path (stageRetryScope e)) ran,
    post.active,⟨c.placed.fit,m,put,post.slots⟩,post.current,post.zero,post.sprec,post.token⟩

end Quic.PacketBuild.ARM64
