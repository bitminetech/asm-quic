import Proofs.QuicFrameStreamRISCV64Round

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 6500000

def lengthLog (b : Buffers) (q : Request) (tail : List Event) :=
  roundLog b q.stop 3 (lengthBit q) (fun _ _ => tail)

def offsetLog (b : Buffers) (q : Request) (tail : List Event) :=
  roundLog b q.stop 2 (offsetBit q) (lengthLog b q tail)

def fieldsLog (b : Buffers) (q : Request) (tail : List Event) (ts : List Nat) :=
  roundLog b q.stop 1 true (offsetLog b q tail) q.first ts

def prefixWords (q : Request) (id off len : Varint) : List Address :=
  [BitVec.ofNat 64 q.conn,BitVec.ofNat 64 id.val,BitVec.ofNat 64 off.val,BitVec.ofNat 64 len.val]

structure Parsed (a : Invocation) (load : Load .linuxRV) (t : RAMMachine) (id off len : Varint) (i : Nat) : Prop where
  state : Reading a (prefixWords a.input.q id off len) 1 i t
  pc : At (a := a) load t 134
  cursor : i ≤ a.input.q.stop
  answer : decoded a.input = if len.val ≤ a.input.q.stop - i then
    some ⟨id,off.val,i,if lengthBit a.input.q then len.val else a.input.q.stop - i,
      finBit a.input.q⟩ else none

def Short (a : Invocation) (load : Load .linuxRV) (t : RAMMachine) :=
  decoded a.input = none ∧ Epilogue a (original a) t ∧ At (a := a) load t 196

theorem readFields (e : Loaded load a)
    (tail : List Event) (post : RAMMachine → Prop)
    (done : ∀ {u : RAMMachine} {id off len : Varint} {i : Nat},
      Parsed a load u id off len i → ∃ v, Runs a tail u v ∧ post v)
    (head : Reading a [BitVec.ofNat 64 a.input.q.conn] 8 a.input.q.first s)
    (pc : At (a := a) load s 50) :
    ∃ t, Runs a (fieldsLog a.b a.input.q tail (selectors a.input)) s t ∧
      (Short a load t ∨ post t) := by
  have cap := a.input.cap
  have start := a.input.ordered
  have g := e.geometry
  have bits := requestBits a.input.q a.input.lo a.input.hi
  rw [fieldsLog,selectors_eq g a.input]
  let f := cpuRead (original a)
  let q := a.input.q
  have cnt : counts q = 0 + enabled (lengthBit q) + enabled (offsetBit q) + enabled true := by
    rw [Nat.zero_add]; rfl
  rw [cnt]
  obtain ⟨r,x⟩ := scan f a.b.packet q.stop q.first cap true
  match r with
  | none =>
    obtain ⟨t,run,ep,pt⟩ := shortRound e head pc start bits.2.1 x
      (offsetLog a.b q tail) (0 + enabled (lengthBit q) + enabled (offsetBit q))
    refine ⟨t,run,.inl ⟨?_,ep,pt⟩⟩
    obtain ⟨_,fail⟩ := x.truncated cap
    rw [decoded_eq g]
    change fields q.stop (offsetBit q) (lengthBit q) (finBit q) (V3.slice f a.b.packet q.first q.stop) = _
    simp [fields,fail]
  | some (id,j) =>
    have hj := (x.bounds start).2.1
    obtain ⟨u,qu,pu,first⟩ := goodRound e head pc start bits.2.1 x (by decide) (by simp)
      (0 + enabled (lengthBit q) + enabled (offsetBit q))
    change Reading a [BitVec.ofNat 64 q.conn,BitVec.ofNat 64 id.val] 4 j u at qu
    change At (a := a) load u 50 at pu
    obtain ⟨v,y⟩ := scan f a.b.packet q.stop j cap (offsetBit q)
    match v with
    | none =>
      obtain ⟨t,run,ep,pt⟩ := shortRound e qu pu hj bits.2.2.1 y
        (lengthLog a.b q tail) (0 + enabled (lengthBit q))
      refine ⟨t,first (offsetLog a.b q tail) t run,.inl ⟨?_,ep,pt⟩⟩
      rw [decoded_eq g]
      change fields q.stop (offsetBit q) (lengthBit q) (finBit q) (V3.slice f a.b.packet q.first q.stop) = _
      have fail := y.missing cap
      cases x with
      | read _ _ _ raw => simp [fields,raw,fail]
    | some (off,k) =>
      have hk := (y.bounds hj).2.1
      obtain ⟨w,qw,pw,second⟩ := goodRound e qu pu hj bits.2.2.1 y (by decide) (by simp)
        (0 + enabled (lengthBit q))
      change Reading a [BitVec.ofNat 64 q.conn,BitVec.ofNat 64 id.val,BitVec.ofNat 64 off.val] 2 k w at qw
      change At (a := a) load w 50 at pw
      obtain ⟨v,z⟩ := scan f a.b.packet q.stop k cap (lengthBit q)
      match v with
      | none =>
        obtain ⟨t,run,ep,pt⟩ := shortRound e qw pw hk bits.2.2.2.1 z (fun _ _ => tail) 0
        refine ⟨t,first (offsetLog a.b q tail) t (second (lengthLog a.b q tail) t run),
          .inl ⟨?_,ep,pt⟩⟩
        rw [decoded_eq g]
        change fields q.stop (offsetBit q) (lengthBit q) (finBit q) (V3.slice f a.b.packet q.first q.stop) = _
        have fail := z.missing cap
        cases x with
        | read _ _ _ raw => simp [fields,raw,y.fieldValue,finish,fail]
      | some (len,l) =>
        obtain ⟨t,qt,pt,last⟩ := goodRound e qw pw hk bits.2.2.2.1 z (by decide) (by simp) 0
        have parsed : Parsed a load t id off len l := by
          refine ⟨qt,pt,(z.bounds hk).2.1,?_⟩
          rw [decoded_eq g]
          exact fieldResult cap start x y z
        obtain ⟨a',run,post'⟩ := done parsed
        exact ⟨a',first (offsetLog a.b q tail) a'
          (second (lengthLog a.b q tail) a' (last (fun _ _ => tail) a' run)),.inr post'⟩

end Quic.FrameStream.RISCV64
