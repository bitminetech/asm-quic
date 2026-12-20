import Proofs.QuicAppFramesRISCV64Commit
import Proofs.QuicAppFramesRISCV64Admission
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
set_option maxHeartbeats 220000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.AppFrames.State} {c : Control}


noncomputable def turnLog (α : Type) (b : Buffers) (calls : Calls .linuxRV) (ring : Load .linuxRV)
    (c : Control) (q : Quic.AppFrames.State) : List (Observation (ControlLog α)) :=
  selectLog (Sum PutLog (Sum RecordLog (Sum MarkLog α))) b ring c q.flags q.pending q.wire.length ++
    if c.action q.flags q.pending (b.q.room-q.wire.length) q.gate then
      controlBytesLog (Sum RecordLog (Sum MarkLog α)) b calls q.wire.length c ++
        commitLog α b calls q.gate.referenceCount c
    else []

theorem turnRoom (b : Buffers) (orig : Bytes) (q : Quic.AppFrames.State) :
    q.room (readRequest b orig) = b.q.room - q.wire.length := by
  simp only [Quic.AppFrames.State.room,readRequest,request]

theorem turnControl (e : Loaded l a) (gates : GateImage a ring) (put : PutImage a)
    (recImage : RecordImage a) (mark : MarkImage a) (rest : Children RAMMachine)
    (c : Control) (h : Scheduled l a s (guardEntry c) q) :
    let log := turnLog rest.Log a.b a.calls ring c q
    ∃ t, Route engine .linuxRV a.b (controlChildren a put ring rest) log s t ∧
      Scheduled l a t (controlEnd c) (control (readRequest a.b (bytes a a.initial)) q c) ∧
      ∀ charge, cost (controlCharge charge) log ≤ 232 := by
  obtain ⟨act,m,bank,view⟩ := h
  obtain ⟨v,path,ready,slots,limit⟩ := selectControl e gates
    (varintChildren a put (recordChildren a (markChildren a rest))) c act bank
    (view.gate e.geometry) (view.keep.protected .linuxRV) view.flags view.retirement view.room
  dsimp only
  rw [control_action,turnLog]
  rw [turnRoom]
  by_cases go : c.action q.flags q.pending (a.b.q.room - q.wire.length) q.gate = true
  · rw [if_pos go] at ready slots
    rw [if_pos go,if_pos go]
    obtain ⟨want,space,allowed⟩ := Control.emitting go
    have fit : q.wire.length + c.reserve ≤ a.b.q.room := by have := view.room;omega
    obtain ⟨u,m',run,next,placed,kept⟩ := controlBytes e put ring
      (recordChildren a (markChildren a rest)) c ready slots view want fit
    obtain ⟨t,last,done⟩ := commitControl (q := q) e put recImage mark ring rest c next kept
      (view.encode e.geometry fit placed) allowed
    refine ⟨t,.append path (.append run last),done,?_⟩
    intro charge
    rw [costAppend,costAppend]
    exact Nat.le_trans (Nat.add_le_add (limit (varintCharge (recordCharge (markCharge charge))))
      (Nat.add_le_add (controlBytesCost (recordCharge (markCharge charge)) a.b a.calls q.wire.length c)
        (commitCost charge a.b a.calls q.gate.referenceCount c))) (by decide)
  · rw [if_neg go] at ready slots
    rw [if_neg go,if_neg go,List.append_nil]
    exact ⟨v,path,⟨ready,m,slots,view⟩,fun charge =>
      Nat.le_trans (limit (varintCharge (recordCharge (markCharge charge)))) (by decide)⟩

end Quic.AppFrames.RISCV64
