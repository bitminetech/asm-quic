import Proofs.QuicFrameStreamRISCV64Count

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


structure Split (a : Invocation) (h : Header) (s : RAMMachine) : Prop where
  base : Epilogue a (original a) s
  words : Records .linuxRV a.b (bytes a s) (countWords a.input.q h)
  answer : decoded a.input = some h
  state : HasWord s 9 (a.b.state)
  packet : HasWord s 18 (a.b.packet)
  output : HasWord s 19 (a.b.output)
  cursor : HasWord s 5 (BitVec.ofNat 64 h.cursor)
  skip : HasWord s 7 (BitVec.ofNat 64 h.skip)
  fin : HasWord s 28 (BitVec.ofNat 64 h.size.fin)
  next : HasWord s 21 (BitVec.ofNat 64 h.next)
  init : Initialized s

def splitLog (p : Buffers) : List Event :=
  [⟨p.entry + 156, 4, []⟩,
   ⟨p.entry + 160, 4, []⟩,
   ⟨p.entry + 164, 4, []⟩]

theorem splitFields (e : Loaded load a) {h : Header} (d : Counted a h s) (p55 : At (a := a) load s 156) :
    ∃ t, Runs a (splitLog (buffers a)) s t ∧ Split a h t ∧ At (a := a) load t 168 := by
  have c := d.base
  have plus : BitVec.ofNat 64 h.cursor + BitVec.ofNat 64 h.count = BitVec.ofNat 64 h.next :=
    (BitVec.ofNat_add _ _).symm
  obtain ⟨r55,p56⟩ := one_add e p55 (by decide) (lhs := 5) (rhs := 28) (dst := 21)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ d.cursor d.length rfl
  rw [plus] at r55 p56
  let u56 := regStep load.actualEntry 156 s 21 (BitVec.ofNat 64 h.next)
  change At (a := a) load u56 160 at p56
  obtain ⟨r56,p57⟩ := one_andi e p56 (by decide) (src := 5) (dst := 7)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (d.cursor.regKeep (by decide)) 7 rfl
  have low : BitVec.ofNat 64 h.cursor &&& sign_extend (m := 64) (7 : BitVec 12) =
      BitVec.ofNat 64 h.skip := skipMask e.geometry d.answer
  rw [low] at r56 p57
  let u57 := regStep load.actualEntry 160 u56 7 (BitVec.ofNat 64 h.skip)
  change At (a := a) load u57 164 at p57
  have kind : HasWord u57 20 (BitVec.ofNat 64 a.input.q.kind) := ((d.kind).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r57,p58⟩ := one_andi e p57 (by decide) (src := 20) (dst := 28)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ kind 1 rfl
  have fin : BitVec.ofNat 64 a.input.q.kind &&& sign_extend (m := 64) (1 : BitVec 12) =
      BitVec.ofNat 64 h.size.fin := finMask e.geometry d.answer
  rw [fin] at r57 p58
  have run := r55.append (r56.append r57)
  refine ⟨_,?_,⟨⟨c.frame.mem p58.frame rfl,c.view,c.spill,(((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)⟩,d.words,d.answer,
    (((d.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((d.packet).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((d.output).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((d.cursor).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (word_set (n := 7) (validReg _ (by decide)) _).regKeep (by decide),word_set (validReg _ (by decide)) _,((word_set (n := 21) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide),d.init.write.write.write⟩,p58⟩
  simpa only [observe,splitLog,e.entry,e.width,List.cons_append,List.nil_append] using run

end Quic.FrameStream.RISCV64
