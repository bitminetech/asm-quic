import Proofs.QuicOnClientHelloRISCV64InnerBounds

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

def shortFieldLog (k : InnerField) (b : Buffers) :=
  boundsLog k b ++ decodeRejectLog b

theorem shortField (k : InnerField) (e : Loaded l a) (c : Children RAMMachine)
    (h : FieldAt l a s (guardOffset k) cur last q mark)
    (input : Window a.b (bytes a s) cur last xs ys) (short : xs.length < 2) :
    ∃ t, Route engine .linuxRV a.b c ((shortFieldLog k a.b).map Observation.step) s t ∧
      Rejected a t malformed := by
  obtain ⟨u,run,atError,_⟩ := bounds k e c h input
  rw [if_pos short] at atError
  obtain ⟨t,err,reject⟩ := decodeReject e c atError.scan.exit atError.scan.outside
  rw [shortFieldLog,List.map_append]
  exact ⟨_,run.append err,reject⟩

def safeLog (k : InnerField) (b : Buffers) (cur : Address) (α : Type) :=
  (boundsLog k b).map Observation.step ++ fieldLog k.reader b cur α

def afterField (k : InnerField) := cursorOffset k.reader + 6

structure ValueAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) (cur last : Address)
    (xs ys : Wire) (q : Offers) (mark : Address) (n : Nat) : Prop where
  scan : ScanAt l a s off q mark
  input : Window a.b (bytes a s) cur last xs ys
  next : HasWord s 10 cur
  value : HasWord s 11 (BitVec.ofNat 64 n)
  bound : n < 65536
  limit : HasWord s 19 last

theorem safeField (k : InnerField) (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : FieldAt l a s (guardOffset k) cur last q mark)
    (input : Window a.b (bytes a s) cur last (hi::lo::xs) ys)
    (limit : HasWord s 19 last)
    (read : Rd16.reference 2 hi lo = some n) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (safeLog k a.b cur rest.Log) s t ∧
      ValueAt l a t (afterField k) (cur+2) last xs ys q mark n ∧
      (HasWord s 23 last → HasWord t 23 last) ∧
      ∀ tag, TagAt a s tag → TagAt a t tag := by
  obtain ⟨u,check,start,mem,two,outer,savedEnd⟩ := bounds k e (decodedChildren a rest) h input
  rw [if_neg (by simp)] at start
  have live : Window a.b (bytes a u) cur last (hi::lo::xs) ys := by rw [mem];exact input
  have f := start.scan.exit
  obtain ⟨t,run,r⟩ := readField k.reader e z rest f.pc f.sp start.start two
    (show Span a.b (bytes a u) cur (hi::lo::(xs ++ ys)) from live.span) read
  have bound : n < 65536 := by
    have data : OnEE.word (hi::lo::xs) = some (n,xs) := by simp [OnEE.word,read]
    obtain ⟨_,_,_,_,bound⟩ := word_read data
    exact bound
  refine ⟨_,check.append run,⟨r.scan e start.scan,live.moveWord e.geometry r.reply.changed,r.next,r.result,bound,?_⟩,?_,?_⟩
  · exact r.kept (j := 19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (outer limit)
  · intro prior
    exact r.kept (j := 23) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (savedEnd prior)
  intro tag prior
  unfold TagAt
  rw [r.reply.changed.word 144 (by decide) (by decide),mem]
  exact prior

end Quic.OnClientHello.RISCV64.Inner
