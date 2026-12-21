import Proofs.QuicStreamTellRISCV64Opening

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

variable {mode : OpenMode}

def blockedLog (a : Invocation) (mode : OpenMode) (rest : Children RAMMachine) (log : RoomLog) :
    List (Observation (Sum RoomLog rest.Log)) :=
  (((openingLog a.b mode).map Observation.step) ++ decisionLog a .opened rest log) ++
    (finishZeroLog a.b).map Observation.step

structure BlockedResult (a : Invocation) (mode : OpenMode) (rest : Children RAMMachine)
    (log : RoomLog) (t : RAMMachine) : Prop where
  checked : CheckedRoom a .opened log
  path : Route engine .linuxRV a.b (roomChildren a rest) (blockedLog a mode rest log) a.initial t
  first : First engine .linuxRV a.b (roomChildren a rest) a.initial t
  unique : ∀ u, First engine .linuxRV a.b (roomChildren a rest) a.initial u → t = u
  returned : restores a t
  status : HasWord t 10 0
  memory : Unchanged .linuxRV a.b (bytes a a.initial) (bytes a t)
  referenceEq : reference (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) =
    readState a.b (bytes a a.initial) a.queue

theorem runBlocked (e : Loaded l a) (image : RoomImage a) (rest : Children RAMMachine)
    (h : OnEntry (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) mode) (ok : Opening mode)
    (small : room (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) < 40) :
    ∃ log t, BlockedResult a mode rest log t := by
  obtain ⟨log,s,pre,act,bank,seen⟩ := openingDecision e image rest h ok
  rw [checkedPC,if_pos (show room (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) < requiredSpace .opened from small)] at act
  obtain ⟨t,last,regs,status,mem⟩ := throughZero e (roomChildren a rest) act bank
  have path := pre.append last
  have stop : engine.pc t = some a.b.ret := regs.1
  obtain ⟨first,uniq⟩ := path.complete e.geometry.separate deterministic stop
  exact ⟨log,t,seen,path,first,uniq,regs,status,mem,by rw [entered h ok,if_pos small]⟩

theorem pairBlocked {other : Invocation} {l' : Load .linuxRV} (rest : Children RAMMachine)
    (left : Loaded l a) (right : Loaded l' other) (same : a.b = other.b)
    (links : a.calls = other.calls) (z : RoomImage a) (z' : RoomImage other)
    (ok : Opening mode)
    (one : OnEntry (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) mode) (small : room (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) < 40)
    (two : OnEntry (readRequest other.b (bytes other other.initial)) (readState other.b (bytes other other.initial) other.queue) mode) (small' : room (readRequest other.b (bytes other other.initial)) (readState other.b (bytes other other.initial) other.queue) < 40) :
    ∃ log t u, BlockedResult a mode rest log t ∧ BlockedResult other mode rest log u ∧
      Route engine .linuxRV other.b (roomChildren other rest) (blockedLog a mode rest log) other.initial u := by
  obtain ⟨log,t,ht⟩ := runBlocked left z rest one ok small
  obtain ⟨log',u,hu⟩ := runBlocked right z' rest two ok small'
  obtain rfl := ht.checked.same hu.checked same links
  refine ⟨_,t,u,ht,hu,?_⟩
  have eq : blockedLog a mode rest log = blockedLog other mode rest log := by
    unfold blockedLog decisionLog queryLog
    rw [same]
    rfl
  rw [eq]
  exact hu.path

end Quic.StreamTell.RISCV64
