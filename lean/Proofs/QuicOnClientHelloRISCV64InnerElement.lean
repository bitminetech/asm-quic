import Proofs.QuicOnClientHelloRISCV64InnerPosition

noncomputable section
namespace Quic.OnClientHello.RISCV64.Inner
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

def nextPC : ListHeader → Nat
  | .versions => 690
  | .groups => 828
  | .shares => 974

def element : ListHeader → InnerField
  | .versions => .version
  | .groups => .group
  | .shares => .shareGroup

def entryTestLog (kind : ListHeader) (p : Quic.Put24.Contract.Profile) (b : Buffers) : List Event :=
  match kind with
  | .versions => versionsTestLog b
  | .groups => groupsTestLog b
  | .shares => sharesTestLog b

def entryPositionLog (kind : ListHeader) (p : Quic.Put24.Contract.Profile) (b : Buffers) : List Event :=
  match kind with
  | .versions => versionsPositionLog b
  | .groups => groupsPositionLog b
  | .shares => sharesPositionLog b


theorem testEntries (kind : ListHeader) (e : Loaded l a) (c : Children RAMMachine)
    (h : EntriesAt l a s (loopPC kind) cur last xs ys q mark) :
    ∃ t, Route engine .linuxRV a.b c ((entryTestLog kind .linuxRV a.b).map Observation.step) s t ∧
      EntriesAt l a t (if xs = [] then 458 else nextPC kind) cur last xs ys q mark := by
  cases kind with
  | versions => exact versionsTest e c h
  | groups => exact groupsTest e c h
  | shares => exact sharesTest e c h

theorem endEntries (kind : ListHeader) (e : Loaded l a) (c : Children RAMMachine)
    (h : EntriesAt l a s (loopPC kind) cur last [] ys q mark) :
    ∃ t, Route engine .linuxRV a.b c ((entryTestLog kind .linuxRV a.b).map Observation.step) s t ∧
      LoopAt l a t 458 last ys q mark := by
  obtain ⟨t,run,done⟩ := testEntries kind e c h
  rw [if_pos rfl] at done
  exact ⟨t,run,done.scan,done.input.empty,done.limit⟩

theorem positionEntry (kind : ListHeader) (e : Loaded l a) (c : Children RAMMachine)
    (h : EntriesAt l a s (nextPC kind) cur last xs ys q mark) :
    ∃ t, Route engine .linuxRV a.b c ((entryPositionLog kind .linuxRV a.b).map Observation.step) s t ∧
      FieldAt l a t (guardOffset (element kind)) cur last q mark ∧
      EntriesAt l a t (guardOffset (element kind)) cur last xs ys q mark := by
  cases kind with
  | versions => exact versionsPosition e c h
  | groups => exact groupsPosition e c h
  | shares => exact sharesPosition e c h

def beforeEntryLog (kind : ListHeader) (p : Quic.Put24.Contract.Profile) (b : Buffers) :=
  entryTestLog kind p b ++ entryPositionLog kind p b

theorem beforeEntry (kind : ListHeader) (e : Loaded l a) (c : Children RAMMachine)
    (h : EntriesAt l a s (loopPC kind) cur last (hi::xs) ys q mark) :
    ∃ t, Route engine .linuxRV a.b c ((beforeEntryLog kind .linuxRV a.b).map Observation.step) s t ∧
      FieldAt l a t (guardOffset (element kind)) cur last q mark ∧
      EntriesAt l a t (guardOffset (element kind)) cur last (hi::xs) ys q mark := by
  obtain ⟨u,r,v⟩ := testEntries kind e c h
  rw [if_neg (by simp)] at v
  obtain ⟨t,p,done⟩ := positionEntry kind e c v
  rw [beforeEntryLog,List.map_append]
  exact ⟨t,r.append p,done⟩

def oddLog (kind : ListHeader) (p : Quic.Put24.Contract.Profile) (b : Buffers) :=
  beforeEntryLog kind p b ++ shortFieldLog (element kind) b

theorem oddEntry (kind : ListHeader) (e : Loaded l a) (c : Children RAMMachine)
    (h : EntriesAt l a s (loopPC kind) cur last [hi] ys q mark) :
    ∃ t, Route engine .linuxRV a.b c ((oddLog kind .linuxRV a.b).map Observation.step) s t ∧
      Rejected a t malformed := by
  obtain ⟨u,r,v,w⟩ := beforeEntry kind e c h
  obtain ⟨t,p,done⟩ := shortField (element kind) e c v w.input (by simp)
  rw [oddLog,List.map_append]
  exact ⟨t,r.append p,done⟩

structure ElementAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) (cur last : Address)
    (xs ys : Wire) (q : Offers) (mark : Address) (n : Nat) : Prop where
  val : ValueAt l a s off cur last xs ys q mark n
  endPtr : HasWord s 23 last

theorem ElementAt.entries {off : Nat} (h : ElementAt l a s off cur last xs ys q mark n) :
    EntriesAt l a s off cur last xs ys q mark :=
  ⟨h.val.scan,h.val.input,h.val.next,h.val.limit,h.endPtr⟩

def elementLog (kind : ListHeader) (p : Quic.Put24.Contract.Profile) (b : Buffers) (cur : Address) (α : Type) :=
  (beforeEntryLog kind p b).map Observation.step ++ safeLog (element kind) b cur α

theorem readElement (kind : ListHeader) (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : EntriesAt l a s (loopPC kind) cur last (hi::lo::xs) ys q mark) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (elementLog kind .linuxRV a.b cur rest.Log) s t ∧
      ElementAt l a t (afterField (element kind)) (cur+2) last xs ys q mark (suiteCode hi lo) := by
  obtain ⟨u,r,v,w⟩ := beforeEntry kind e (decodedChildren a rest) h
  obtain ⟨t,p,done,kept,_⟩ := safeField (element kind) e z rest v w.input w.limit
    (show Rd16.reference 2 hi lo = some (suiteCode hi lo) from rfl)
  exact ⟨t,r.append p,done,kept w.endPtr⟩

end Quic.OnClientHello.RISCV64.Inner
