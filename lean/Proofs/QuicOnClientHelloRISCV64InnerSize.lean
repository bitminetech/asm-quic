import Proofs.QuicOnClientHelloRISCV64InnerEntry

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

variable {tail : Wire}

theorem byteScan {origin : RAMMachine} {n prev : Nat} {k : ByteField}
    (h : Octet.Reloaded l a k origin s cur n) (e : Loaded l a)
    (start : ScanAt l a origin prev q mark) :
    ScanAt l a s (Octet.cursorOffset k + 6) q mark := by
  have same := h.reply.changed.kept
  refine ⟨h.exit start.exit,start.outside.trans same,start.deferred.preserved e.geometry same,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h.kept (j := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) start.conn
  · exact h.kept (j := 20) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) start.limit
  · exact h.kept (j := 26) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) start.work
  · exact h.kept (j := 18) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) start.tls
  · exact h.kept (j := 25) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) start.base
  · exact h.kept (j := 22) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) start.key
  · exact h.kept (j := 24) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) start.group
  · exact h.kept (j := 21) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) start.flags
  · intro data eq
    rw [h.reply.changed.word 152 (by decide) (by decide),
        h.reply.changed.word 160 (by decide) (by decide)]
    exact start.params _ eq

def versionsLengthLog (b : Buffers) (cur : Address) (α : Type) :=
  (versionSizeLog b).map Observation.step ++
    Octet.fieldLog .versions b cur α

theorem readVersionsLength (e : Loaded l a) (y : Octet.DecoderImage a) (rest : Children RAMMachine)
    (h : PayloadAt l a s 638 cur xs ys q mark 43)
    (field : OnClientHello.byte xs = some (n,tail)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest))
      (versionsLengthLog a.b cur rest.Log) s t ∧
      ValueAt l a t 678 (cur+1) (endOf cur xs) tail ys q mark n := by
  obtain ⟨hi,eq,read,bound⟩ := byte_read field
  obtain ⟨u,pre,ready,live,limit⟩ := guardVersionSize e (decodedChildren a (Octet.decodedChildren a rest)) h
  rw [if_neg (hasByte field)] at ready
  conv at live => arg 5; rw [eq]
  have f := ready.scan.exit
  obtain ⟨t,run,r⟩ := Octet.readField .versions e y rest
    f.pc f.sp ready.start
    (show Span a.b (bytes a u) cur (hi::(tail ++ ys)) from live.span) read
  refine ⟨_,pre.append run,byteScan r e ready.scan,live.moveByte e.geometry r.reply.changed,
    r.next,r.result,by omega,?_⟩
  exact r.kept (j := 19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) limit

def shortVersionsLog (b : Buffers) :=
  versionSizeLog b ++ decodeRejectLog b

theorem shortVersions (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s 638 cur xs ys q mark 43)
    (bad : OnClientHello.byte xs = none) :
    ∃ t, Route engine .linuxRV a.b c ((shortVersionsLog a.b).map Observation.step) s t ∧
      Rejected a t malformed := by
  obtain ⟨u,pre,ready,live,_⟩ := guardVersionSize e c h
  rw [if_pos (noByte bad)] at ready
  obtain ⟨t,run,done⟩ := decodeReject e c ready.scan.exit ready.scan.outside
  rw [shortVersionsLog,List.map_append]
  exact ⟨_,pre.append run,done⟩

def groupsLengthLog (b : Buffers) (cur : Address) (α : Type) :=
  (groupsSizeLog b).map Observation.step ++
    safeLog .groups b cur (Sum (List Rd8.TraceEvent) α)

theorem readGroupsLength (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : PayloadAt l a s 760 cur xs ys q mark 10)
    (field : OnEE.word xs = some (n,tail)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest))
      (groupsLengthLog a.b cur rest.Log) s t ∧
      ValueAt l a t 816 (cur+2) (endOf cur xs) tail ys q mark n := by
  obtain ⟨hi,lo,eq,read,_⟩ := word_read field
  obtain ⟨u,pre,ready,live,limit⟩ := groupsSize e (decodedChildren a (Octet.decodedChildren a rest)) h
  conv at live => arg 5; rw [eq]
  obtain ⟨t,run,done,_⟩ := safeField .groups e z (Octet.decodedChildren a rest) ready live limit read
  exact ⟨_,pre.append run,done⟩

def shortGroupsLog (b : Buffers) :=
  groupsSizeLog b ++ shortFieldLog .groups b

theorem shortGroups (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s 760 cur xs ys q mark 10)
    (bad : OnEE.word xs = none) :
    ∃ t, Route engine .linuxRV a.b c ((shortGroupsLog a.b).map Observation.step) s t ∧
      Rejected a t malformed := by
  obtain ⟨u,pre,ready,live,_⟩ := groupsSize e c h
  obtain ⟨t,run,done⟩ := shortField .groups e c ready live (wordShort bad)
  rw [shortGroupsLog,List.map_append]
  exact ⟨_,pre.append run,done⟩

def sharesLengthLog (b : Buffers) (cur : Address) (α : Type) :=
  (sharesSizeLog b).map Observation.step ++
    safeLog .shares b cur (Sum (List Rd8.TraceEvent) α)

theorem readSharesLength (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : PayloadAt l a s 906 cur xs ys q mark 51)
    (field : OnEE.word xs = some (n,tail)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest))
      (sharesLengthLog a.b cur rest.Log) s t ∧
      ValueAt l a t 962 (cur+2) (endOf cur xs) tail ys q mark n := by
  obtain ⟨hi,lo,eq,read,_⟩ := word_read field
  obtain ⟨u,pre,ready,live,limit⟩ := sharesSize e (decodedChildren a (Octet.decodedChildren a rest)) h
  conv at live => arg 5; rw [eq]
  obtain ⟨t,run,done,_⟩ := safeField .shares e z (Octet.decodedChildren a rest) ready live limit read
  exact ⟨_,pre.append run,done⟩

def shortSharesLog (b : Buffers) :=
  sharesSizeLog b ++ shortFieldLog .shares b

theorem shortShares (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s 906 cur xs ys q mark 51)
    (bad : OnEE.word xs = none) :
    ∃ t, Route engine .linuxRV a.b c ((shortSharesLog a.b).map Observation.step) s t ∧
      Rejected a t malformed := by
  obtain ⟨u,pre,ready,live,_⟩ := sharesSize e c h
  obtain ⟨t,run,done⟩ := shortField .shares e c ready live (wordShort bad)
  rw [shortSharesLog,List.map_append]
  exact ⟨_,pre.append run,done⟩

end Quic.OnClientHello.RISCV64.Inner
