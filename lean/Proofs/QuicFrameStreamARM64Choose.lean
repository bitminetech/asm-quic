import Proofs.QuicFrameStreamARM64Measure

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)

def selectedHeader (q : Request) (id off len : Varint) (i : Nat) : Header :=
  ⟨id,off.val,i,if lengthBit q then len.val else q.stop - i,finBit q⟩

def partialWords (q : Request) (h : Header) : List Address :=
  [BitVec.ofNat 64 q.conn,BitVec.ofNat 64 h.id.val,BitVec.ofNat 64 h.offset]

structure Chosen (a : Invocation os) (h : Header) (s : State) : Prop where
  base : Epilogue a (original a) s
  words : Records os.profile a.b (bytes s.mem) (partialWords a.input.q h)
  answer : decoded a.input = some h
  state : reg s 19 = a.b.state
  packet : reg s 20 = a.b.packet
  output : reg s 21 = a.b.output
  kind : reg s 22 = BitVec.ofNat 64 a.input.q.kind
  cursor : reg s 9 = BitVec.ofNat 64 h.cursor
  length : reg s 11 = BitVec.ofNat 64 h.count

def choiceLog (p : Buffers) (_q : Request) : List Event :=
  [⟨p.entry + 176, 4, []⟩,
   ⟨p.entry + 180, 4, []⟩]

theorem choose (e : Loaded load a) {id off len : Varint} {i : Nat}
    (d : Measured a id off len i s) (p44 : At a s 176)
    (ok : decoded a.input = some (selectedHeader a.input.q id off len i)) :
    ∃ t, Runs a (choiceLog a.b a.input.q) s t ∧
      Chosen a (selectedHeader a.input.q id off len i) t ∧ At a t 184 := by
  have c := d.base
  have words : Records os.profile a.b (bytes s.mem)
      (partialWords a.input.q (selectedHeader a.input.q id off len i)) := by
    intro n hn
    change n < 3 at hn
    have casesN : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases casesN with rfl|rfl|rfl <;> exact d.words _ (by simp [prefixWords])
  have flag := (requestBits a.input.q a.input.lo a.input.hi).2.2.2.1
  let u45 := opf27f02df s
  have r44 := site44 e p44
  have p45 : At a u45 180 := by
    refine ⟨?_,p44.live,p44.frame⟩
    change s.pc + 4 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  let u46 := op9a8b010b u45
  have r45 := site45 e p45
  have p46 : At a u46 184 := by
    refine ⟨?_,p45.live,p45.frame⟩
    change u45.pc + 4 = _
    rw [p45.pc,BitVec.add_assoc]
    rfl
  have run := r44.append (r45)
  refine ⟨u46,run,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,words,ok,
    d.state,d.packet,d.output,d.kind,d.cursor,?_⟩,p46⟩
  change (if (reg s 22 &&& 2#64 == 0#64) then reg s 8 else reg s 11) = _
  rw [d.kind,d.remain,d.length]
  by_cases b : BitVec.ofNat 64 a.input.q.kind &&& 2#64 = 0#64 <;>
    simp [selectedHeader,flag,b]

end Quic.FrameStream.ARM64
