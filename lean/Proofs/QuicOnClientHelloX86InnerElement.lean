import Proofs.QuicOnClientHelloX86InnerPosition

namespace Quic.OnClientHello.X86_64.Inner
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

def nextPC : ListHeader → Nat
  | .versions => 1248
  | .groups => 1518
  | .shares => 1796

def element : ListHeader → InnerField
  | .versions => .version
  | .groups => .group
  | .shares => .shareGroup

def entryTestLog (kind : ListHeader) (p : Profile) (b : Buffers) : List Event :=
  match kind with
  | .versions => versionsTestLog p b
  | .groups => groupsTestLog p b
  | .shares => sharesTestLog p b

def entryPositionLog (kind : ListHeader) (p : Profile) (b : Buffers) : List Event :=
  match kind with
  | .versions => versionsPositionLog p b
  | .groups => groupsPositionLog p b
  | .shares => sharesPositionLog p b


theorem testEntries (kind : ListHeader) (e : Loaded l a) (c : Children Cpu)
    (h : EntriesAt a s (loopPC kind) cur last xs ys q mark) :
    ∃ t, Route engine os.profile a.b c ((entryTestLog kind os.profile a.b).map Observation.step) s t ∧
      EntriesAt a t (if xs = [] then 823 else nextPC kind) cur last xs ys q mark := by
  cases kind with
  | versions => exact versionsTest e c h
  | groups => exact groupsTest e c h
  | shares => exact sharesTest e c h

theorem endEntries (kind : ListHeader) (e : Loaded l a) (c : Children Cpu)
    (h : EntriesAt a s (loopPC kind) cur last [] ys q mark) :
    ∃ t, Route engine os.profile a.b c ((entryTestLog kind os.profile a.b).map Observation.step) s t ∧
      LoopAt a t 823 last ys q mark := by
  obtain ⟨t,run,done⟩ := testEntries kind e c h
  rw [if_pos rfl] at done
  exact ⟨t,run,done.scan,done.input.empty,done.limit⟩

theorem positionEntry (kind : ListHeader) (e : Loaded l a) (c : Children Cpu)
    (h : EntriesAt a s (nextPC kind) cur last xs ys q mark) :
    ∃ t, Route engine os.profile a.b c ((entryPositionLog kind os.profile a.b).map Observation.step) s t ∧
      FieldAt a t (guardOffset (element kind)) cur last q mark ∧
      EntriesAt a t (guardOffset (element kind)) cur last xs ys q mark := by
  cases kind with
  | versions => exact versionsPosition e c h
  | groups => exact groupsPosition e c h
  | shares => exact sharesPosition e c h

def beforeEntryLog (kind : ListHeader) (p : Profile) (b : Buffers) :=
  entryTestLog kind p b ++ entryPositionLog kind p b

theorem beforeEntry (kind : ListHeader) (e : Loaded l a) (c : Children Cpu)
    (h : EntriesAt a s (loopPC kind) cur last (hi::xs) ys q mark) :
    ∃ t, Route engine os.profile a.b c ((beforeEntryLog kind os.profile a.b).map Observation.step) s t ∧
      FieldAt a t (guardOffset (element kind)) cur last q mark ∧
      EntriesAt a t (guardOffset (element kind)) cur last (hi::xs) ys q mark := by
  obtain ⟨u,r,v⟩ := testEntries kind e c h
  rw [if_neg (by simp)] at v
  obtain ⟨t,p,done⟩ := positionEntry kind e c v
  rw [beforeEntryLog,List.map_append]
  exact ⟨t,r.append p,done⟩

def oddLog (kind : ListHeader) (p : Profile) (b : Buffers) :=
  beforeEntryLog kind p b ++ shortFieldLog (element kind) p b

theorem oddEntry (kind : ListHeader) (e : Loaded l a) (c : Children Cpu)
    (h : EntriesAt a s (loopPC kind) cur last [hi] ys q mark) :
    ∃ t, Route engine os.profile a.b c ((oddLog kind os.profile a.b).map Observation.step) s t ∧
      Rejected a t malformed := by
  obtain ⟨u,r,v,w⟩ := beforeEntry kind e c h
  obtain ⟨t,p,done⟩ := shortField (element kind) e c v w.input (by simp)
  rw [oddLog,List.map_append]
  exact ⟨t,r.append p,done⟩

structure ElementAt (a : Invocation os) (s : Cpu) (off : Nat) (cur last : Address)
    (xs ys : Wire) (q : Offers) (mark : Address) (n : Nat) : Prop where
  val : ValueAt a s off cur last xs ys q mark n
  endPtr : wordAt (bytes s.mem) (cell os.profile a.b 16) = last

theorem ElementAt.entries {off : Nat} (h : ElementAt a s off cur last xs ys q mark n) :
    EntriesAt a s off cur last xs ys q mark :=
  ⟨h.val.scan,h.val.input,h.val.next,h.val.limit,h.endPtr⟩

def elementLog (kind : ListHeader) (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  (beforeEntryLog kind p b).map Observation.step ++ safeLog (element kind) p b cur α

theorem readElement (kind : ListHeader) (e : Loaded l a) (z : DecoderImage a) (rest : Children Cpu)
    (h : EntriesAt a s (loopPC kind) cur last (hi::lo::xs) ys q mark) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (elementLog kind os.profile a.b cur rest.Log) s t ∧
      ElementAt a t (afterField (element kind)) (cur+2) last xs ys q mark (suiteCode hi lo) := by
  obtain ⟨u,r,v,w⟩ := beforeEntry kind e (decodedChildren a rest) h
  obtain ⟨t,p,done,kept,_⟩ := safeField (element kind) e z rest v w.input w.limit
    (show Rd16.reference 2 hi lo = some (suiteCode hi lo) from rfl)
  exact ⟨t,r.append p,done,kept w.endPtr⟩

end Quic.OnClientHello.X86_64.Inner
