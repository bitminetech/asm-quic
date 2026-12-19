import Proofs.QuicFrameStreamRISCV64Header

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


structure Measured (a : Invocation) (id off len : Varint) (i : Nat) (s : RAMMachine) : Prop where
  base : Epilogue a (original a) s
  words : Records .linuxRV a.b (bytes a s) (prefixWords a.input.q id off len)
  state : HasWord s 9 (a.b.state)
  packet : HasWord s 18 (a.b.packet)
  output : HasWord s 19 (a.b.output)
  kind : HasWord s 20 (BitVec.ofNat 64 a.input.q.kind)
  cursor : HasWord s 5 (BitVec.ofNat 64 i)
  length : HasWord s 28 (BitVec.ofNat 64 len.val)
  remain : HasWord s 7 (BitVec.ofNat 64 (a.input.q.stop - i))
  init : Initialized s

def measureLog (p : Buffers) : List Event :=
  [⟨p.entry + 134, 4, []⟩,
   ⟨p.entry + 138, 2, [(.read, frameBase p + 104, 8)]⟩,
   ⟨p.entry + 140, 4, []⟩]

theorem measure (e : Loaded load a) {id off len : Varint} {i : Nat}
    (d : Parsed a load s id off len i) :
    ∃ t, Runs a (measureLog (buffers a)) s t ∧ Measured a id off len i t ∧
      At (a := a) load t (if a.input.q.stop - i < len.val then 196 else 144) := by
  have p48 := d.pc
  have h := d.state.fixed
  have c := h.base
  have hi := d.cursor
  have cap := a.input.cap
  have size := len.isLt
  have remaining : BitVec.ofNat 64 a.input.q.stop - BitVec.ofNat 64 i =
      BitVec.ofNat 64 (a.input.q.stop - i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def];simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  have diff : (BitVec.ofNat 64 (a.input.q.stop - i)).toNat = a.input.q.stop - i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have vl : (BitVec.ofNat 64 len.val).toNat = len.val := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have cell := e.geometry.args_fit 24 (by decide) (by decide)
  have pos : frameBase (buffers a) + 104 = a.b.args .linuxRV + BitVec.ofNat 64 24 := by
    rw [args_eq,BitVec.add_assoc];rfl
  have val : wordAt (bytes a s) (frameBase (buffers a) + 104) = BitVec.ofNat 64 len.val := by
    rw [pos]
    exact h.words 3 (by simp [prefixWords])
  obtain ⟨r48,p49⟩ := one_sub e p48 (by decide) (lhs := 11) (rhs := 5) (dst := 7)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.stop d.state.cursor rfl
  rw [remaining] at r48 p49
  let u49 := regStep load.actualEntry 134 s 7 (BitVec.ofNat 64 (a.input.q.stop - i))
  change At (a := a) load u49 138 at p49
  let target := frameBase (buffers a) + 104
  have scope : canRead a.b target 8 := by
    unfold target; rw [pos]
    exact ⟨by decide,cell.aligned,.inr (.inr (.inl cell.read))⟩
  have fit : target.toNat + 8 ≤ 2^64 := by unfold target;rw [pos]; exact cell.fit
  have count : mappedBytes (mapping a u49) target 8 = BitVec.ofNat 64 len.val :=
    (mappedWord (m := bytes a s) fit rfl).trans val
  have sp : HasWord u49 2 (frameBase (buffers a)) := c.sp.regKeep (by decide)
  obtain ⟨r49,p50⟩ := one_load8 e p49 (by decide) (src := 2) (dst := 28)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp 104 rfl target rfl scope (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [count] at r49 p50
  let u50 := regStep load.actualEntry 138 u49 28 (BitVec.ofNat 64 len.val)
  change At (a := a) load u50 140 at p50
  have lhs : HasWord u50 7 (BitVec.ofNat 64 (a.input.q.stop - i)) := (word_set (n := 7) (validReg _ (by decide)) _).regKeep (by decide)
  have rhs : HasWord u50 28 (BitVec.ofNat 64 len.val) := word_set (validReg _ (by decide)) _
  have path := one_bltu e p50 (by decide) (lhs := 7) (rhs := 28) (target := 196)
    56 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) lhs rhs rfl (pc_relative _ _ rfl) (by decide)
  simp only [diff,vl,decide_eq_true_eq] at path
  by_cases b : a.input.q.stop - i < len.val
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r50,next⟩ := path
    have run := r48.append (r49.append r50)
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(((c.sp).regKeep (by decide)).regKeep (by decide)).jump⟩,h.words,
      (((h.state).regKeep (by decide)).regKeep (by decide)).jump,
      (((h.packet).regKeep (by decide)).regKeep (by decide)).jump,
      (((h.output).regKeep (by decide)).regKeep (by decide)).jump,
      (((h.kind).regKeep (by decide)).regKeep (by decide)).jump,
      (((d.state.cursor).regKeep (by decide)).regKeep (by decide)).jump,
      rhs.jump,lhs.jump,h.init.write.write.jump⟩,next⟩
    simpa only [observe,measureLog,e.entry,e.width,reg2 sp,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r50,next⟩ := path
    have run := r48.append (r49.append r50)
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(((c.sp).regKeep (by decide)).regKeep (by decide)).skip⟩,h.words,
      (((h.state).regKeep (by decide)).regKeep (by decide)).skip,
      (((h.packet).regKeep (by decide)).regKeep (by decide)).skip,
      (((h.output).regKeep (by decide)).regKeep (by decide)).skip,
      (((h.kind).regKeep (by decide)).regKeep (by decide)).skip,
      (((d.state.cursor).regKeep (by decide)).regKeep (by decide)).skip,
      rhs.skip,lhs.skip,h.init.write.write.skip⟩,next⟩
    simpa only [observe,measureLog,e.entry,e.width,reg2 sp,List.cons_append,List.nil_append] using run

end Quic.FrameStream.RISCV64
