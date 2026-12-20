import Proofs.QuicOnClientHelloRISCV64Bounds

noncomputable section
namespace Quic.OnClientHello.RISCV64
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
variable {q : Offers} {mark cur : Address} {xs : Wire} {hi lo : UInt8} {n : Nat}

def shortFieldLog (k : ExtensionField) (b : Buffers) :=
  boundsLog k b ++ decodeRejectLog b

theorem shortField (k : ExtensionField) (e : Loaded l a) (c : Children RAMMachine)
    (h : FieldAt l a s (guardOffset k) cur q mark)
    (input : Span a.b (bytes a s) cur xs) (short : xs.length < 2) :
    ∃ t, Route engine .linuxRV a.b c ((shortFieldLog k a.b).map Observation.step) s t ∧
      Rejected a t malformed := by
  obtain ⟨u,run,atError,_⟩ := bounds k e c h input
  rw [if_pos short] at atError
  obtain ⟨t,err,reject⟩ := decodeReject e c atError.scan.exit atError.scan.outside
  rw [shortFieldLog,List.map_append]
  exact ⟨_,run.append err,reject⟩

def safeLog (k : ExtensionField) (b : Buffers) (cur : Address) (α : Type) :=
  (boundsLog k b).map Observation.step ++ fieldLog k.reader b cur α

def afterField (k : ExtensionField) := cursorOffset k.reader + 6

structure ValueAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) (cur : Address)
    (xs : Wire) (q : Offers) (mark : Address) (n : Nat) : Prop where
  scan : ScanAt l a s off q mark
  input : Span a.b (bytes a s) cur xs
  next : HasWord s 10 cur
  value : HasWord s 11 (BitVec.ofNat 64 n)
  bound : n < 65536

def TagAt (a : Invocation) (s : RAMMachine) (tag : Nat) : Prop :=
  wordAt (bytes a s) (cell .linuxRV a.b 144) = BitVec.ofNat 64 tag

theorem safeField (k : ExtensionField) (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : FieldAt l a s (guardOffset k) cur q mark)
    (input : Span a.b (bytes a s) cur (hi::lo::xs))
    (read : Rd16.reference 2 hi lo = some n) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (safeLog k a.b cur rest.Log) s t ∧
      ValueAt l a t (afterField k) (cur+2) xs q mark n ∧
      ∀ tag, TagAt a s tag → TagAt a t tag := by
  obtain ⟨u,check,start,mem,two,_⟩ := bounds k e (decodedChildren a rest) h input
  rw [if_neg (by simp)] at start
  have live : Span a.b (bytes a u) cur (hi::lo::xs) := by rw [mem];exact input
  have f := start.scan.exit
  obtain ⟨t,run,r⟩ := readField k.reader e z rest f.pc f.sp start.start two
    live read
  have bound : n < 65536 := by
    have data : OnEE.word (hi::lo::xs) = some (n,xs) := by simp [OnEE.word,read]
    obtain ⟨_,_,_,_,bound⟩ := word_read data
    exact bound
  refine ⟨_,check.append run,⟨r.scan e start.scan,live.moveWord e.geometry r.reply.changed,r.next,r.result,bound⟩,?_⟩
  intro tag prior
  unfold TagAt
  rw [r.reply.changed.word 144 (by decide) (by decide),mem]
  exact prior

end Quic.OnClientHello.RISCV64
