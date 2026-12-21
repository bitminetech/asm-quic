import Proofs.QuicFramesOutRISCV64AckTimers

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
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

open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {flags : UInt64}

variable {t : RAMMachine} {f : AckFrame.Interval} {rs : List AckFrame.Interval} {z : AckImage a}

theorem AtAck.reply (h : AtAck a s) (e : Loaded l a)
    (shape : a.b.ranges = f::rs) (done : AckEvidence a z s t (ackJob a.b f rs)) :
    AckReply .linuxRV a.b (bytes a a.initial) (bytes a t) (dataSlots a) := by
  have free : ackFree .linuxRV (dataSlots a) := by
    simp [ackFree,dataSlots,saved,sharedOffset]
  exact h.bank.ackReply e.geometry (fun v fit => mappedWord fit rfl)
    e.fields free shape done.report done.frame.2

def ackUpdateLog (b : Buffers) := (ackMoveLog b ++ ackResetLog b) ++ clearAckLog b

def ackTail (b : Buffers) :=
  ackTestLog b ++ (if ackValue b = 0 then [] else ackUpdateLog b)

theorem ackFinish (e : Loaded l a) (h : Active l a s 170 0)
    (send : wantsAck a.b = true)
    (reply : AckReply .linuxRV a.b (bytes a a.initial) (bytes a s) (dataSlots a)) :
    ∃ t, Path engine .linuxRV a.b (ackTail a.b) s t ∧
      Live l a t 474 (afterAck a.b (bytes a a.initial)) := by
  have g := e.geometry
  obtain ⟨u,test,mem,reg,h1⟩ := ackTest e h reply.value
  obtain ⟨m,bank,dv⟩ := reply.data
  have bu : Installed .linuxRV a.b m (bytes a u) (dataSlots a) := by
    rw [(bytes_mem_congr (a := a) mem)];exact bank
  unfold ackTail
  by_cases empty : ackValue a.b = 0
  · have zero := (ackZero reply.fit).mp empty
    rw [if_pos empty,List.append_nil,noAckCommit send _ zero]
    rw [if_pos empty] at h1
    refine ⟨u,test,?_,m,bu,dv⟩
    have len : (beforeCommit a.b (bytes a a.initial)).app.wire.length = 0 := by
      change (ackPayload a.b).length = 0
      rw [zero];rfl
    rw [len]
    exact h1
  · rw [if_neg empty,ackCommit send _ (mt (ackZero reply.fit).mpr empty)]
    rw [if_neg empty] at h1
    obtain ⟨v,move,mem2,h2⟩ := ackMove e h1 reg empty
    have bv : Installed .linuxRV a.b m (bytes a v) (dataSlots a) := by
      rw [(bytes_mem_congr (a := a) mem2)];exact bu
    obtain ⟨w,timers,h3,bw⟩ := ackReset e h2 bv
    have dv1 := dv.store g .count 0 (by intro h;cases h)
    have dv2 := dv1.store g .deadline 0xffffffffffffffff (by intro h;cases h)
    obtain ⟨t,flags,h4,bt⟩ := clearAckControl e h3 bw dv2.spaceFlags
    have dv3 := dv2.store g .keys ((beforeCommit a.b (bytes a a.initial)).app.gate.spaceFlags &&& ~~~16)
      (by intro h;cases h)
    exact ⟨t,test.append ((move.append timers).append flags),h4,_,bt,dv3⟩

end Quic.FramesOut.RISCV64
