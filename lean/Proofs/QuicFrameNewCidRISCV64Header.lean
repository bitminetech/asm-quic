import Proofs.QuicFrameNewCidMetadata
import Proofs.QuicFrameNewCidDecode
import Proofs.QuicFrameNewCidRISCV64Round

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.FrameStream (scan)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 6500000

abbrev decoded (a : Invocation) :=
  parse a.input.q.stop (wire a.input.q (view (original a) a.b.packet))

def priorLog (b : Buffers) (q : Request) (tail : List Event) :=
  roundLog b q.stop 2 (fun _ _ => tail)

def fieldsLog (b : Buffers) (q : Request) (tail : List Event) (ts : List Nat) :=
  roundLog b q.stop 1 (priorLog b q tail) q.first ts

def prefixWords (q : Request) (seq prior : Varint) : List Address :=
  [BitVec.ofNat 64 q.conn,BitVec.ofNat 64 seq.val,BitVec.ofNat 64 prior.val]

structure Parsed (a : Invocation) (load : Load .linuxRV) (t : RAMMachine) (seq prior : Varint) (i : Nat) : Prop where
  state : Produced a (prefixWords a.input.q seq prior) 4 i (BitVec.ofNat 64 prior.val) t
  pc : At (a := a) load t 120
  cursor : i ≤ a.input.q.stop
  publicData : metadata a.b (original a) =
    some (info (cpuRead (original a)) a.b.packet a.b.stop i seq prior)
  answer : decoded a = finish a.input.q.stop seq.val prior.val
    (V3.slice (cpuRead (original a)) a.b.packet i a.input.q.stop)

def Short (a : Invocation) (load : Load .linuxRV) (t : RAMMachine) :=
  decoded a = none ∧ Epilogue a (original a) t ∧ At (a := a) load t 470

theorem readFields (e : Loaded load a)
    (tail : List Event) (post : RAMMachine → Prop)
    (done : ∀ {u : RAMMachine} {seq prior : Varint} {i : Nat},
      Parsed a load u seq prior i → ∃ v, Runs a tail u v ∧ post v)
    (head : Reading a [BitVec.ofNat 64 a.input.q.conn] 16 a.input.q.first s)
    (pc : At (a := a) load s 46) :
    ∃ t, Runs a (fieldsLog a.b a.input.q tail (picks a a.input.q.first 2)) s t ∧
      (Short a load t ∨ post t) := by
  have cap := e.cap
  have start : a.input.q.first ≤ a.input.q.stop := e.geometry.order
  let f := cpuRead (original a)
  let q := a.input.q
  have eq : decoded a = Quic.FrameNewCid.decode q.stop (V3.slice f a.b.packet q.first q.stop) := by
    unfold decoded
    exact (congrArg (parse q.stop) (packetSlice e.geometry a.input)).trans (parse_decode _ _)
  obtain ⟨r,x⟩ := scan f a.b.packet q.stop q.first cap true
  match r with
  | none =>
    obtain ⟨t,run,ep,pt⟩ := shortRound e head pc start x (priorLog a.b q tail) 1
    refine ⟨t,run,.inl ⟨?_,ep,pt⟩⟩
    obtain ⟨_,fail⟩ := x.truncated cap
    rw [eq]
    simp [Quic.FrameNewCid.decode,q,f,fail]
  | some (seq,j) =>
    have hj := (x.bounds start).2.1
    obtain ⟨u,qu,pu,first⟩ := goodRound e head pc start x (by decide) (by simp) 1
    change Produced a [BitVec.ofNat 64 q.conn,BitVec.ofNat 64 seq.val] 8 j (BitVec.ofNat 64 seq.val) u at qu
    change At (a := a) load u 46 at pu
    obtain ⟨v,y⟩ := scan f a.b.packet q.stop j cap true
    match v with
    | none =>
      obtain ⟨t,run,ep,pt⟩ := shortRound e qu.reading pu hj y (fun _ _ => tail) 0
      refine ⟨t,first (priorLog a.b q tail) t run,.inl ⟨?_,ep,pt⟩⟩
      rw [eq]
      obtain ⟨_,fail⟩ := y.truncated cap
      cases x with
      | read _ _ _ raw => simp [Quic.FrameNewCid.decode,q,f,raw,fail]
    | some (prior,k) =>
      obtain ⟨w,qw,pw,second⟩ := goodRound e qu.reading pu hj y (by decide) (by simp) 0
      have parsed : Parsed a load w seq prior k := by
        refine ⟨qw,pw,(y.bounds hj).2.1,?_,?_⟩
        · have last := (y.bounds hj).2.1
          cases x with
          | read _ _ _ raw =>
            cases y with
            | read _ _ _ raw' => exact metadata_eq e.geometry a.input last raw raw'
        rw [eq]
        cases x with
        | read _ _ _ raw =>
          cases y with
          | read _ _ _ raw' => simp [Quic.FrameNewCid.decode,q,f,raw,raw']
      obtain ⟨t,run,post'⟩ := done parsed
      exact ⟨t,first (priorLog a.b q tail) t (second (fun _ _ => tail) t run),.inr post'⟩

end Quic.FrameNewCid.RISCV64
