import Proofs.QuicFramesOutARM64AckTimers

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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

open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {flags : UInt64}

variable {t : Arm64.State} {f : AckFrame.Interval} {rs : List AckFrame.Interval} {z : AckImage a}

theorem AtAck.reply (h : AtAck a s) (e : Loaded l a)
    (shape : a.b.ranges = f::rs) (done : AckEvidence a z s t (ackJob a.b f rs)) :
    AckReply os.profile a.b (bytes a.initial.mem) (bytes t.mem) (dataSlots a) := by
  have free : ackFree os.profile (dataSlots a) := by
    cases os <;> simp [ackFree,dataSlots,saved,sharedOffset,Quic.HeapAlloc.ARM64.OS.profile]
  exact h.bank.ackReply e.geometry (fun v fit => Quic.TPWrite.ARM64.read_word _ _ fit)
    e.fields free shape done.report done.frame.outside

def ackUpdateLog (b : Buffers) := (ackMoveLog b ++ ackResetLog b) ++ clearAckLog b

def ackTail (p : Profile) (b : Buffers) :=
  ackTestLog p b ++ (if ackValue b = 0 then [] else ackUpdateLog b)

theorem ackFinish (e : Loaded l a) (h : Active a s 212 0)
    (send : wantsAck a.b = true)
    (reply : AckReply os.profile a.b (bytes a.initial.mem) (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (ackTail os.profile a.b) s t ∧
      Live a t 564 (afterAck a.b (bytes a.initial.mem)) := by
  have g := e.geometry
  obtain ⟨u,test,mem,reg,h1⟩ := ackTest e h reply.value
  obtain ⟨m,bank,dv⟩ := reply.data
  have bu : Installed os.profile a.b m (bytes u.mem) (dataSlots a) := by
    rw [mem];exact bank
  unfold ackTail
  by_cases empty : ackValue a.b = 0
  · have zero := (ackZero reply.fit).mp empty
    rw [if_pos empty,List.append_nil,noAckCommit send _ zero]
    rw [if_pos empty] at h1
    refine ⟨u,test,?_,m,bu,dv⟩
    have len : (beforeCommit a.b (bytes a.initial.mem)).app.wire.length = 0 := by
      change (ackPayload a.b).length = 0
      rw [zero];rfl
    rw [len]
    exact h1
  · rw [if_neg empty,ackCommit send _ (mt (ackZero reply.fit).mpr empty)]
    rw [if_neg empty] at h1
    obtain ⟨v,move,mem2,h2⟩ := ackMove e h1 reg empty
    have bv : Installed os.profile a.b m (bytes v.mem) (dataSlots a) := by
      rw [mem2];exact bu
    obtain ⟨w,timers,h3,bw⟩ := ackReset e h2 bv
    have dv1 := dv.store g .count 0 (by intro h;cases h)
    have dv2 := dv1.store g .deadline 0xffffffffffffffff (by intro h;cases h)
    obtain ⟨t,flags,h4,bt⟩ := clearAckControl e h3 bw dv2.spaceFlags
    have dv3 := dv2.store g .keys ((beforeCommit a.b (bytes a.initial.mem)).app.gate.spaceFlags &&& ~~~16)
      (by intro h;cases h)
    exact ⟨t,test.append ((move.append timers).append flags),h4,_,bt,dv3⟩

end Quic.FramesOut.ARM64
