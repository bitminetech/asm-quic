import Proofs.QuicOnClientHelloX86InnerEntry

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

variable {tail : Wire}

theorem byteScan {origin : Cpu} {n prev : Nat} {k : ByteField}
    (h : Octet.Reloaded a k origin s cur n) (e : Loaded l a)
    (start : ScanAt a origin prev q mark) :
    ScanAt a s (Octet.wordOffset k + 63) q mark := by
  have same := h.reply.changed.kept
  refine ⟨h.exit start.exit,start.outside.trans same,start.deferred.preserved e.geometry same,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (h.kept .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.conn
  · exact (h.kept .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.limit
  · exact (h.kept .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.work
  · exact (h.kept .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.tls
  · exact (h.kept .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start.base
  · rw [h.reply.changed.word 8 (by cases os <;> decide) (by cases os <;> decide)]
    exact start.key
  · rw [h.reply.changed.word 24 (by cases os <;> decide) (by cases os <;> decide)]
    exact start.group
  · rw [h.reply.changed.word 0 (by cases os <;> decide) (by cases os <;> decide)]
    exact start.flags
  · exact (congrArg Prod.fst h.ambient).trans start.direction
  · intro data eq
    rw [h.reply.changed.word 80 (by cases os <;> decide) (by cases os <;> decide),
        h.reply.changed.word 88 (by cases os <;> decide) (by cases os <;> decide)]
    exact start.params _ eq

def versionsLengthLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  (versionSizeLog b).map Observation.step ++
    Octet.fieldLog .versions p b cur α

theorem readVersionsLength (e : Loaded l a) (y : Octet.DecoderImage a) (rest : Children Cpu)
    (h : PayloadAt a s 1141 cur xs ys q mark 43)
    (field : OnClientHello.byte xs = some (n,tail)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest))
      (versionsLengthLog os.profile a.b cur rest.Log) s t ∧
      ValueAt a t 1219 (cur+1) (endOf cur xs) tail ys q mark n := by
  obtain ⟨hi,eq,read,bound⟩ := byte_read field
  obtain ⟨u,pre,ready,live,limit⟩ := guardVersionSize e (decodedChildren a (Octet.decodedChildren a rest)) h
  rw [if_neg (hasByte field)] at ready
  conv at live => arg 5; rw [eq]
  have f := ready.scan.exit
  obtain ⟨t,run,r⟩ := Octet.readField .versions e y rest
    f.frame f.live f.sp f.pc ready.start ready.scan.direction
    (show Span a.b (bytes u.mem) cur (hi::(tail ++ ys)) from live.span) read
  refine ⟨_,pre.append run,byteScan r e ready.scan,live.moveByte e.geometry r.reply.changed,
    r.next,r.result,by omega,?_⟩
  exact (r.kept .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans limit

def shortVersionsLog (p : Profile) (b : Buffers) :=
  versionSizeLog b ++ decodeRejectLog p b

theorem shortVersions (e : Loaded l a) (c : Children Cpu)
    (h : PayloadAt a s 1141 cur xs ys q mark 43)
    (bad : OnClientHello.byte xs = none) :
    ∃ t, Route engine os.profile a.b c ((shortVersionsLog os.profile a.b).map Observation.step) s t ∧
      Rejected a t malformed := by
  obtain ⟨u,pre,ready,live,_⟩ := guardVersionSize e c h
  rw [if_pos (noByte bad)] at ready
  obtain ⟨t,run,done⟩ := decodeReject e c ready.scan.exit ready.scan.outside
  rw [shortVersionsLog,List.map_append]
  exact ⟨_,pre.append run,done⟩

def groupsLengthLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  (groupsSizeLog b).map Observation.step ++
    safeLog .groups p b cur (Sum (List Rd8.TraceEvent) α)

theorem readGroupsLength (e : Loaded l a) (z : DecoderImage a) (rest : Children Cpu)
    (h : PayloadAt a s 1381 cur xs ys q mark 10)
    (field : OnEE.word xs = some (n,tail)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest))
      (groupsLengthLog os.profile a.b cur rest.Log) s t ∧
      ValueAt a t 1489 (cur+2) (endOf cur xs) tail ys q mark n := by
  obtain ⟨hi,lo,eq,read,_⟩ := word_read field
  obtain ⟨u,pre,ready,live,limit⟩ := groupsSize e (decodedChildren a (Octet.decodedChildren a rest)) h
  conv at live => arg 5; rw [eq]
  obtain ⟨t,run,done,_⟩ := safeField .groups e z (Octet.decodedChildren a rest) ready live limit read
  exact ⟨_,pre.append run,done⟩

def shortGroupsLog (p : Profile) (b : Buffers) :=
  groupsSizeLog b ++ shortFieldLog .groups p b

theorem shortGroups (e : Loaded l a) (c : Children Cpu)
    (h : PayloadAt a s 1381 cur xs ys q mark 10)
    (bad : OnEE.word xs = none) :
    ∃ t, Route engine os.profile a.b c ((shortGroupsLog os.profile a.b).map Observation.step) s t ∧
      Rejected a t malformed := by
  obtain ⟨u,pre,ready,live,_⟩ := groupsSize e c h
  obtain ⟨t,run,done⟩ := shortField .groups e c ready live (wordShort bad)
  rw [shortGroupsLog,List.map_append]
  exact ⟨_,pre.append run,done⟩

def sharesLengthLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  (sharesSizeLog b).map Observation.step ++
    safeLog .shares p b cur (Sum (List Rd8.TraceEvent) α)

theorem readSharesLength (e : Loaded l a) (z : DecoderImage a) (rest : Children Cpu)
    (h : PayloadAt a s 1659 cur xs ys q mark 51)
    (field : OnEE.word xs = some (n,tail)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest))
      (sharesLengthLog os.profile a.b cur rest.Log) s t ∧
      ValueAt a t 1767 (cur+2) (endOf cur xs) tail ys q mark n := by
  obtain ⟨hi,lo,eq,read,_⟩ := word_read field
  obtain ⟨u,pre,ready,live,limit⟩ := sharesSize e (decodedChildren a (Octet.decodedChildren a rest)) h
  conv at live => arg 5; rw [eq]
  obtain ⟨t,run,done,_⟩ := safeField .shares e z (Octet.decodedChildren a rest) ready live limit read
  exact ⟨_,pre.append run,done⟩

def shortSharesLog (p : Profile) (b : Buffers) :=
  sharesSizeLog b ++ shortFieldLog .shares p b

theorem shortShares (e : Loaded l a) (c : Children Cpu)
    (h : PayloadAt a s 1659 cur xs ys q mark 51)
    (bad : OnEE.word xs = none) :
    ∃ t, Route engine os.profile a.b c ((shortSharesLog os.profile a.b).map Observation.step) s t ∧
      Rejected a t malformed := by
  obtain ⟨u,pre,ready,live,_⟩ := sharesSize e c h
  obtain ⟨t,run,done⟩ := shortField .shares e c ready live (wordShort bad)
  rw [shortSharesLog,List.map_append]
  exact ⟨_,pre.append run,done⟩

end Quic.OnClientHello.X86_64.Inner
