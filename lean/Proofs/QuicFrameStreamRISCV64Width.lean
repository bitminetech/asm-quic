import Proofs.QuicFrameStreamRISCV64Read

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


open Quic.Vget (tagWidth Word)

private theorem widthWord (b : BitVec 8) :
    (1#64 <<< ((((b.zeroExtend 64 : Word) >>> (6 : Nat)).toNat) % 64)) = BitVec.ofNat 64 (tagWidth b) := by
  have h := b.isLt
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64), Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : b.toNat / 2^6 < 64)]
  apply BitVec.eq_of_toNat_eq
  simp [tagWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]


structure Selected (a : Invocation) (xs : List Address) (k : Address) (i : Nat) (s : RAMMachine) : Prop where
  reading : Reading a xs k i s
  first : HasWord s 13 ((octet a i).zeroExtend 64)
  width : HasWord s 14 (BitVec.ofNat 64 (widthAt a i))
  available : HasWord s 15 (BitVec.ofNat 64 a.input.q.stop - BitVec.ofNat 64 i)

def widthLog (p : Buffers) : List Event :=
  [⟨p.entry + 72, 4, []⟩,
   ⟨p.entry + 76, 4, []⟩,
   ⟨p.entry + 78, 4, []⟩,
   ⟨p.entry + 82, 4, []⟩]

theorem selectWidth (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (q : Reading a xs k i s) (p28 : At (a := a) load s 72)
    (first : HasWord s 13 ((octet a i).zeroExtend 64)) :
    ∃ t, Runs a (widthLog (buffers a)) s t ∧ Selected a xs k i t ∧ At (a := a) load t 86 := by
  have h := q.fixed
  have c := h.base
  let b := octet a i
  let tag := (b.zeroExtend 64 : Address) >>> (6 : Nat)
  obtain ⟨r28,p29⟩ := one_srli e p28 (by decide) (src := 13) (dst := 14)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ first 6 rfl
  let u29 := regStep load.actualEntry 72 s 14 tag
  change At (a := a) load u29 76 at p29
  obtain ⟨r29,p30⟩ := one_addi e p29 (by decide) (src := 0) (dst := 16)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u30 := regStep load.actualEntry 76 u29 16 1
  change At (a := a) load u30 78 at p30
  have x : HasWord u30 16 1#64 := word_set (validReg _ (by decide)) _
  have y : HasWord u30 14 tag := (word_set (n := 14) (validReg _ (by decide)) _).regKeep (by decide)
  obtain ⟨r30,p31⟩ := one_sll e p30 (by decide) (lhs := 16) (rhs := 14) (dst := 14)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ x y rfl
  have sh : (Sail.BitVec.extractLsb tag 5 0).toNat = tag.toNat % 64 := by
    change (BitVec.extractLsb' 0 6 tag).toNat = _
    rw [← BitVec.setWidth_ushiftRight_eq_extractLsb,BitVec.ushiftRight_zero,BitVec.toNat_setWidth]
  have w : 1#64 <<< (Sail.BitVec.extractLsb tag 5 0).toNat = BitVec.ofNat 64 (widthAt a i) := by
    rw [sh]
    exact widthWord _
  rw [w] at r30 p31
  let u31 := regStep load.actualEntry 78 u30 14 (BitVec.ofNat 64 (widthAt a i))
  change At (a := a) load u31 82 at p31
  have left : HasWord u31 11 (BitVec.ofNat 64 a.input.q.stop) := (((h.stop).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have right : HasWord u31 5 (BitVec.ofNat 64 i) := (((q.cursor).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r31,p32⟩ := one_sub e p31 (by decide) (lhs := 11) (rhs := 5) (dst := 15)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ left right rfl
  have run := r28.append (r29.append (r30.append r31))
  refine ⟨_,?_,⟨⟨⟨⟨c.frame.mem p32.frame rfl,c.view,c.spill,((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)⟩,
    h.words,
    ((((h.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    ((((h.packet).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    ((((h.output).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    ((((h.kind).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    ((((h.stop).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    ((((h.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    ((((h.ptr).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    ((((h.mask).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    h.init.write.write.write.write⟩,((((q.cursor).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)⟩,
    ((((first).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),(word_set (n := 14) (validReg _ (by decide)) _).regKeep (by decide),word_set (validReg _ (by decide)) _⟩,p32⟩
  simpa only [observe,widthLog,e.entry,e.width,List.cons_append,List.nil_append] using run

end Quic.FrameStream.RISCV64
