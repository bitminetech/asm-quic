import Proofs.QuicFrameStreamX86Measure

namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open EthLib.Networking.Quic (Varint)

def selectedHeader (q : Request) (id off len : Varint) (i : Nat) : Header :=
  ⟨id,off.val,i,if lengthBit q then len.val else q.stop - i,finBit q⟩

def partialWords (q : Request) (h : Header) : List Address :=
  [BitVec.ofNat 64 q.conn,BitVec.ofNat 64 h.id.val,BitVec.ofNat 64 h.offset]

structure Chosen (a : Invocation os) (h : Header) (s : Cpu) : Prop where
  base : Epilogue a (original a) s
  words : Records os.profile a.b (bytes s.mem) (partialWords a.input.q h)
  answer : decoded a.input = some h
  state : s.regs.rbx = a.b.state
  packet : s.regs.rbp = a.b.packet
  output : s.regs.r12 = a.b.output
  kind : s.regs.r13 = BitVec.ofNat 64 a.input.q.kind
  cursor : s.regs.r10 = BitVec.ofNat 64 h.cursor
  length : s.regs.rax = BitVec.ofNat 64 h.count

def choiceLog (p : Buffers) (_q : Request) : List Event :=
  [⟨p.entry + 166, 4, []⟩,
   ⟨p.entry + 170, 4, []⟩]

theorem lowBit (v : Address) (u : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .b (Value.trunc .b v &&& 2#64) u f) =
      decide (v &&& 2#64 = 0#64) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,BitVec.and_assoc]

theorem choose (e : Loaded load a) {id off len : Varint} {i : Nat}
    (d : Measured a id off len i s) (p49 : At a s 166)
    (ok : decoded a.input = some (selectedHeader a.input.q id off len i)) :
    ∃ t, Runs a (choiceLog a.b a.input.q) s t ∧
      Chosen a (selectedHeader a.input.q id off len i) t ∧ At a t 174 := by
  have c := d.base
  have words : Records os.profile a.b (bytes s.mem)
      (partialWords a.input.q (selectedHeader a.input.q id off len i)) := by
    intro n hn
    change n < 3 at hn
    have casesN : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases casesN with rfl|rfl|rfl <;> exact d.words _ (by simp [prefixWords])
  have flag := (requestBits a.input.q a.input.lo a.input.hi).2.2.2.1
  let u50 := op41f6c502 s
  have r49 := site49 e p49
  have p50 : At a u50 170 := by
    refine ⟨?_,p49.live,p49.frame⟩
    change s.rip + 4 = _
    rw [p49.pc,BitVec.add_assoc]
    rfl
  let u51 := op480f44c6 u50
  have r50 := site50 e p50
  have p51 : At a u51 174 := by
    refine ⟨?_,p50.live,p50.frame⟩
    change u50.rip + 4 = _
    rw [p50.pc,BitVec.add_assoc]
    rfl
  have run := r49.append (r50)
  simp only [observe,p49.pc,p50.pc,List.cons_append,List.nil_append] at run
  refine ⟨u51,run,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,words,ok,
    d.state,d.packet,d.output,d.kind,d.cursor,?_⟩,p51⟩
  change (if Cc.e.eval (Flags.logic .b (Value.trunc .b s.regs.r13 &&& 2#64) _ _)
      then s.regs.rsi else s.regs.rax) = _
  rw [lowBit,d.kind,d.remain,d.length]
  by_cases b : BitVec.ofNat 64 a.input.q.kind &&& 2#64 = 0#64 <;>
    simp [selectedHeader,flag,b]

end Quic.FrameStream.X86_64
