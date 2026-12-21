import Proofs.QuicStreamTellPublishedList
import Proofs.QuicStreamTellRISCV64ReceiveGuard

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {kind : Address} {count n : Nat}

variable {inner : Load .linuxRV} {mode : OpenMode}

open Quic.StreamFree.Registered (wordAt wordWritten)

def receivePC : Nat := 190

def regularLog (b : Buffers) : List Event :=
  ((⟨b.entry,fetchWidth b.entry 0,[]⟩ :: initLog b) ++ (prepareLog b ++ ordinaryLog b)) ++ guardLog b

theorem regularEntry (e : Loaded l a) (c : Children RAMMachine)
    (h : OnEntry (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) .ordinary) :
    ∃ t, Route engine .linuxRV a.b c ((regularLog a.b).map Observation.step) a.initial t ∧
      Active l a t receivePC ∧ Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (staged a) ∧
      PublishedList a.b (bytes a a.initial) (bytes a a.initial) (readState a.b (bytes a a.initial) a.queue).count (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) ∧
      reference (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) = receive (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) a.queue := by
  obtain ⟨input⟩ := e.fields
  obtain ⟨s,u,beg,body,bank,act⟩ := ordinaryGate e c h
  obtain ⟨t,path,eq,ready⟩ := guardPath e act (bank.flagsWord e.geometry a.queue) h
  refine ⟨t,?_,ready,by rw [eq];exact bank,input.list e.geometry,?_⟩
  · rw [regularLog,List.map_append,List.map_append,List.map_cons]
    exact (beg.append (.block body ((prepareScope e).append (ordinaryScope e)))).append
      (.block path (guardScope e))
  · change flags (readState a.b (bytes a a.initial) a.queue) &&& 2 = 0 at h
    rw [reference,if_pos h];rfl

theorem clearedPending (w : Address) : (w &&& ~~~2) &&& 2 = 0 := by
  rw [BitVec.and_assoc,show (~~~(2 : Address)) &&& 2 = 0 by decide]
  exact BitVec.and_zero

theorem Published.receiveEntry {rest : Children RAMMachine} {rs : RoomLog} {xs : StreamLog}
    {ys : ConnHandleLog} {u : RAMMachine}
    (pub : Published l a inner rest mode rs xs ys u) (e : Loaded l a)
    (h : OnEntry (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) mode) (ok : Opening mode)
    (enough : 40 ≤ room (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue)) :
    ∃ t, Route engine .linuxRV a.b (noticeChildren a inner rest)
      (openLog a inner rest mode (readState a.b (bytes a a.initial) a.queue).count rs xs ys ++ (guardLog a.b).map Observation.step) a.initial t ∧
      Active l a t receivePC ∧ Installed .linuxRV a.b (openMemory a) (bytes a t) (staged a) ∧
      PublishedList a.b (bytes a a.initial) (openMemory a) (readState a.b (bytes a a.initial) a.queue).count (readRequest a.b (bytes a a.initial)) (afterOpen (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue)) ∧
      reference (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) = receive (readRequest a.b (bytes a a.initial)) (afterOpen (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue)) a.queue := by
  obtain ⟨input⟩ := e.fields
  have g := e.geometry
  have word : wordAt (bytes a u) (a.b.stream+48) = flags (readState a.b (bytes a a.initial) a.queue) &&& ~~~2 := by
    erw [sameWord g.state (g.streamRead (d := 48) (by decide) (by decide)) (pub.bank.state g)]
    exact wordWritten _ _ _
  obtain ⟨t,path,eq,ready⟩ := guardPath e pub.active word (clearedPending _)
  refine ⟨t,pub.route.append (.block path (guardScope e)),ready,by rw [eq];exact pub.bank,
    (input.list g).opened g enough,?_⟩
  rw [entered h ok,if_neg (Nat.not_lt.mpr enough)]
  rfl

end Quic.StreamTell.RISCV64
