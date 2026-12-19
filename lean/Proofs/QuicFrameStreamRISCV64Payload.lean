import Proofs.QuicFrameStreamRISCV64Room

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


open Quic.Vget (firstPayload appendByte)

private theorem firstMask (b : BitVec 8) : b.zeroExtend 64 &&& 63#64 = firstPayload b := by
  apply BitVec.eq_of_toNat_eq
  simp [firstPayload, BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]


def leadLog (p : Buffers) : List Event :=
  [⟨p.entry + 90, 2, []⟩,
   ⟨p.entry + 92, 4, []⟩,
   ⟨p.entry + 96, 4, []⟩]

theorem lead (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (q : Selected a xs k i s) (p33 : At (a := a) load s 90) :
    ∃ t, Runs a (leadLog (buffers a)) s t ∧
      Accumulating a xs k (i+1) (i+widthAt a i) (firstPayload (octet a i)) t ∧ At (a := a) load t 98 := by
  have z := q.reading
  have h := z.fixed
  have c := h.base
  obtain ⟨r33,p34⟩ := one_add e p33 (by decide) (lhs := 14) (rhs := 5) (dst := 14)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ q.width z.cursor rfl
  have eq : BitVec.ofNat 64 (widthAt a i) + BitVec.ofNat 64 i = BitVec.ofNat 64 (i+widthAt a i) := by
    rw [BitVec.ofNat_add,BitVec.add_comm]
  rw [eq] at r33 p34
  let u34 := regStep load.actualEntry 90 s 14 (BitVec.ofNat 64 (i+widthAt a i))
  change At (a := a) load u34 92 at p34
  obtain ⟨r34,p35⟩ := one_andi e p34 (by decide) (src := 13) (dst := 15)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (q.first.regKeep (by decide)) 63 rfl
  have payload : (octet a i).zeroExtend 64 &&& sign_extend (m := 64) (63 : BitVec 12) =
      firstPayload (octet a i) := firstMask _
  rw [payload] at r34 p35
  let u35 := regStep load.actualEntry 92 u34 15 (firstPayload (octet a i))
  change At (a := a) load u35 96 at p35
  have cur : HasWord u35 5 (BitVec.ofNat 64 i) := ((z.cursor).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r35,p36⟩ := one_addi e p35 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ cur 1 rfl
  have run := r33.append (r34.append r35)
  refine ⟨_,?_,⟨⟨⟨⟨⟨c.frame.mem p36.frame rfl,c.view,c.spill,(((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)⟩,
    h.words,
    (((h.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((h.packet).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((h.output).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((h.kind).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((h.stop).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((h.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((h.ptr).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((h.mask).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    h.init.write.write.write⟩,?_⟩,(word_set (n := 15) (validReg _ (by decide)) _).regKeep (by decide)⟩,((word_set (n := 14) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)⟩,p36⟩
  · simpa only [observe,leadLog,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [BitVec.ofNat_add]
    exact word_set (validReg _ (by decide)) _

def appendLog (p : Buffers) : List Event :=
  [⟨p.entry + 110, 2, []⟩,
   ⟨p.entry + 112, 4, []⟩,
   ⟨p.entry + 116, 4, []⟩,
   ⟨p.entry + 118, 2, []⟩]

theorem appendOctet (e : Loaded load a) {xs : List Address} {k v : Address} {i stop : Nat}
    (q : Accumulating a xs k i stop v s) (p39 : At (a := a) load s 110)
    (byte : HasWord s 17 ((octet a i).zeroExtend 64)) :
    ∃ t, Runs a (appendLog (buffers a)) s t ∧
      Accumulating a xs k (i+1) stop (appendByte v (octet a i)) t ∧ At (a := a) load t 98 := by
  have z := q.partialValue.reading
  have h := z.fixed
  have c := h.base
  obtain ⟨r39,p40⟩ := one_slli e p39 (by decide) (src := 15) (dst := 15)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ q.partialValue.result 8 rfl
  let u40 := regStep load.actualEntry 110 s 15 (v <<< (8 : Nat))
  change At (a := a) load u40 112 at p40
  have lhs : HasWord u40 15 (v <<< (8 : Nat)) := word_set (validReg _ (by decide)) _
  obtain ⟨r40,p41⟩ := one_or e p40 (by decide) (lhs := 15) (rhs := 17) (dst := 15)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs (byte.regKeep (by decide)) rfl
  let u41 := regStep load.actualEntry 112 u40 15 (appendByte v (octet a i))
  change At (a := a) load u41 116 at p41
  have cur : HasWord u41 5 (BitVec.ofNat 64 i) := ((z.cursor).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r41,p42⟩ := one_addi e p41 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ cur 1 rfl
  obtain ⟨r42,next⟩ := one_jal e p42 (by decide) (dest := 98) (-20) rfl (pc_relative _ _ rfl) (by decide)
  have run := r39.append (r40.append (r41.append r42))
  refine ⟨_,?_,⟨⟨⟨⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump⟩,
    h.words,
    ((((h.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,
    ((((h.packet).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,
    ((((h.output).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,
    ((((h.kind).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,
    ((((h.stop).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,
    ((((h.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,
    ((((h.ptr).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,
    ((((h.mask).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,
    h.init.write.write.write.jump⟩,?_⟩,((word_set (n := 15) (validReg _ (by decide)) _).regKeep (by decide)).jump⟩,((((q.bound).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump⟩,next⟩
  · simpa only [observe,appendLog,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [BitVec.ofNat_add]
    exact (word_set (validReg _ (by decide)) _).jump

end Quic.FrameStream.RISCV64
