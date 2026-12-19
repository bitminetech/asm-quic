import Proofs.QuicFrameStreamRISCV64Measure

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

def selectedHeader (q : Request) (id off len : Varint) (i : Nat) : Header :=
  ⟨id,off.val,i,if lengthBit q then len.val else q.stop - i,finBit q⟩

def partialWords (q : Request) (h : Header) : List Address :=
  [BitVec.ofNat 64 q.conn,BitVec.ofNat 64 h.id.val,BitVec.ofNat 64 h.offset]

structure Chosen (a : Invocation) (h : Header) (s : RAMMachine) : Prop where
  base : Epilogue a (original a) s
  words : Records .linuxRV a.b (bytes a s) (partialWords a.input.q h)
  answer : decoded a.input = some h
  state : HasWord s 9 (a.b.state)
  packet : HasWord s 18 (a.b.packet)
  output : HasWord s 19 (a.b.output)
  kind : HasWord s 20 (BitVec.ofNat 64 a.input.q.kind)
  cursor : HasWord s 5 (BitVec.ofNat 64 h.cursor)
  length : HasWord s 28 (BitVec.ofNat 64 h.count)
  init : Initialized s

def choicePrefix (p : Buffers) : List Event :=
  [⟨p.entry + 144, 4, []⟩,
   ⟨p.entry + 148, 4, []⟩]

def choiceTail (p : Buffers) : List Event :=
  [⟨p.entry + 152, 4, []⟩]

def choiceLog (p : Buffers) (q : Request) :=
  choicePrefix p ++ if lengthBit q then [] else choiceTail p

theorem choose (e : Loaded load a) {id off len : Varint} {i : Nat}
    (d : Measured a id off len i s) (p51 : At (a := a) load s 144)
    (ok : decoded a.input = some (selectedHeader a.input.q id off len i)) :
    ∃ t, Runs a (choiceLog a.b a.input.q) s t ∧
      Chosen a (selectedHeader a.input.q id off len i) t ∧ At (a := a) load t 154 := by
  have c := d.base
  have words : Records .linuxRV a.b (bytes a s)
      (partialWords a.input.q (selectedHeader a.input.q id off len i)) := by
    intro n hn
    change n < 3 at hn
    have casesN : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases casesN with rfl|rfl|rfl <;> exact d.words _ (by simp [prefixWords])
  have flag := (requestBits a.input.q a.input.lo a.input.hi).2.2.2.1
  obtain ⟨r51,p52⟩ := one_andi e p51 (by decide) (src := 20) (dst := 29)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ d.kind 2 rfl
  let u52 := regStep load.actualEntry 144 s 29 (BitVec.ofNat 64 a.input.q.kind &&& 2#64)
  change At (a := a) load u52 148 at p52
  have test : HasWord u52 29 (BitVec.ofNat 64 a.input.q.kind &&& 2#64) := word_set (validReg _ (by decide)) _
  have path := one_branch e p52 (by decide) (lhs := 29) (rhs := 0) (target := 154)
    .ne 6 _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl) test rfl rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,← flag] at path
  cases b : lengthBit a.input.q with
  | true =>
    simp only [b,if_true] at path
    obtain ⟨r52,pt⟩ := path
    have run := r51.append r52
    refine ⟨_,?_,⟨⟨c.frame.mem pt.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).jump⟩,
      words,ok,
      (d.state.regKeep (by decide)).jump,
      (d.packet.regKeep (by decide)).jump,
      (d.output.regKeep (by decide)).jump,
      (d.kind.regKeep (by decide)).jump,
      (d.cursor.regKeep (by decide)).jump,
      ?_,d.init.write.jump⟩,pt⟩
    · simpa only [choiceLog,b,if_true,List.append_nil,choicePrefix,observe,e.width,e.entry,
        List.cons_append,List.nil_append] using run
    · simp only [selectedHeader,b,if_true]
      exact (d.length.regKeep (by decide)).jump
  | false =>
    simp only [b,Bool.false_eq_true,if_false] at path
    obtain ⟨r52,p53⟩ := path
    let u53 := skipStep load.actualEntry 148 u52
    change At (a := a) load u53 152 at p53
    have rest : HasWord u53 7 (BitVec.ofNat 64 (a.input.q.stop - i)) :=
      (d.remain.regKeep (by decide)).skip
    obtain ⟨r53,pt⟩ := one_add e p53 (by decide) (lhs := 0) (rhs := 7) (dst := 28)
      (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl rest rfl
    rw [BitVec.zero_add] at r53 pt
    have run := (r51.append r52).append r53
    refine ⟨_,?_,⟨⟨c.frame.mem pt.frame rfl,c.view,c.spill,
      (c.sp.regKeep (by decide)).skip.regKeep (by decide)⟩,words,ok,
      (d.state.regKeep (by decide)).skip.regKeep (by decide),
      (d.packet.regKeep (by decide)).skip.regKeep (by decide),
      (d.output.regKeep (by decide)).skip.regKeep (by decide),
      (d.kind.regKeep (by decide)).skip.regKeep (by decide),
      (d.cursor.regKeep (by decide)).skip.regKeep (by decide),
      ?_,d.init.write.skip.write⟩,pt⟩
    · simpa only [choiceLog,b,Bool.false_eq_true,if_false,choicePrefix,choiceTail,observe,e.width,e.entry,
        List.cons_append,List.nil_append] using run
    · simp only [selectedHeader,b,Bool.false_eq_true,if_false]
      exact word_set (validReg _ (by decide)) _

end Quic.FrameStream.RISCV64
