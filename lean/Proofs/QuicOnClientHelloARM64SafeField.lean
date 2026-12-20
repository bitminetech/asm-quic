import Proofs.QuicOnClientHelloARM64Bounds

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur : Address} {xs : Wire} {hi lo : UInt8} {n : Nat}

def shortFieldLog (k : ExtensionField) (p : Profile) (b : Buffers) :=
  boundsLog k b ++ decodeRejectLog p b

theorem shortField (k : ExtensionField) (e : Loaded l a) (c : Children Arm64.State)
    (h : FieldAt a s (guardOffset k) cur q mark)
    (input : Span a.b (bytes s.mem) cur xs) (short : xs.length < 2) :
    ∃ t, Route engine os.profile a.b c ((shortFieldLog k os.profile a.b).map Observation.step) s t ∧
      Rejected a t malformed := by
  obtain ⟨u,run,atError,_⟩ := bounds k e c h input
  rw [if_pos short] at atError
  obtain ⟨t,err,reject⟩ := decodeReject e c atError.scan.exit atError.scan.outside
  rw [shortFieldLog,List.map_append]
  exact ⟨_,run.append err,reject⟩

def safeLog (k : ExtensionField) (p : Profile) (b : Buffers) (cur : Address) (α : Type) :=
  (boundsLog k b).map Observation.step ++ fieldLog k.reader p b cur α

def afterField (k : ExtensionField) := wordOffset k.reader + 60

structure ValueAt (a : Invocation os) (s : Arm64.State) (off : Nat) (cur : Address)
    (xs : Wire) (q : Offers) (mark : Address) (n : Nat) : Prop where
  scan : ScanAt a s off q mark
  input : Span a.b (bytes s.mem) cur xs
  next : reg s 0 = cur
  value : reg s 1 = BitVec.ofNat 64 n
  bound : n < 65536

def TagAt (a : Invocation os) (s : Arm64.State) (tag : Nat) : Prop :=
  wordAt (bytes s.mem) (cell os.profile a.b 32) = BitVec.ofNat 64 tag

theorem safeField (k : ExtensionField) (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (h : FieldAt a s (guardOffset k) cur q mark)
    (input : Span a.b (bytes s.mem) cur (hi::lo::xs))
    (read : Rd16.reference 2 hi lo = some n) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (safeLog k os.profile a.b cur rest.Log) s t ∧
      ValueAt a t (afterField k) (cur+2) xs q mark n ∧
      ∀ tag, TagAt a s tag → TagAt a t tag := by
  obtain ⟨u,check,start,mem,_⟩ := bounds k e (decodedChildren a rest) h input
  rw [if_neg (by simp)] at start
  have live : Span a.b (bytes u.mem) cur (hi::lo::xs) := by rw [mem];exact input
  have f := start.scan.exit
  obtain ⟨t,run,r⟩ := readField k.reader e z rest f.frame f.live f.sp f.pc start.start
    live read
  have bound : n < 65536 := by
    have data : OnEE.word (hi::lo::xs) = some (n,xs) := by simp [OnEE.word,read]
    obtain ⟨_,_,_,_,bound⟩ := word_read data
    exact bound
  refine ⟨_,check.append run,⟨r.scan e start.scan,live.moveWord e.geometry r.reply.changed,r.next,r.result,bound⟩,?_⟩
  intro tag prior
  unfold TagAt
  rw [r.reply.changed.word 32 (by cases os <;> decide) (by cases os <;> decide),mem]
  exact prior

end Quic.OnClientHello.ARM64
