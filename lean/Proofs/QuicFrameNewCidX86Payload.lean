import Proofs.QuicFrameNewCidX86Room

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.Vget (firstPayload appendByte)

private theorem firstMask (b : BitVec 8) : b.zeroExtend 64 &&& 63#64 = firstPayload b := by
  apply BitVec.eq_of_toNat_eq
  simp [firstPayload, BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]


theorem dwordPayload (b : BitVec 8) :
    Value.trunc .d (Value.trunc .d (b.zeroExtend 64) &&& 63#64) = firstPayload b := by
  have m := Quic.V3.X86_64.dwordMask
  rw [show Value.trunc .d (b.zeroExtend 64) = b.zeroExtend 64 from m b,firstMask]
  exact m _

def leadLog (p : Buffers) : List Event :=
  [⟨p.entry + 93, 3, []⟩,
   ⟨p.entry + 96, 4, []⟩,
   ⟨p.entry + 100, 3, []⟩]

theorem lead (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (q : Selected a xs k i s) (p30 : At a s 93) :
    ∃ t, Runs a (leadLog (buffers a)) s t ∧
      Accumulating a xs k (i+1) (i+widthAt a i) (firstPayload (octet a i)) t ∧ At a t 103 := by
  have z := q.reading
  have h := z.fixed
  have c := h.base
  let u31 := op4d01d0 s
  have r30 := site26 e p30
  have p31 : At a u31 96 := by
    refine ⟨?_,p30.live,p30.frame⟩
    change s.rip + 3 = _
    rw [p30.pc,BitVec.add_assoc]
    rfl
  let u32 := op4183e13f u31
  have r31 := site27 e p31
  have p32 : At a u32 100 := by
    refine ⟨?_,p31.live,p31.frame⟩
    change u31.rip + 4 = _
    rw [p31.pc,BitVec.add_assoc]
    rfl
  let u33 := op49ffc2 u32
  have r32 := site28 e p32
  have p33 : At a u33 103 := by
    refine ⟨?_,p32.live,p32.frame⟩
    change u32.rip + 3 = _
    rw [p32.pc,BitVec.add_assoc]
    rfl
  have run := r30.append (r31.append (r32))
  simp only [observe,p30.pc,p31.pc,p32.pc,List.cons_append,List.nil_append] at run
  refine ⟨u33,run,⟨⟨⟨⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,h.words,h.state,h.packet,h.output,h.stop,h.src,h.ptr,h.mask⟩,?_⟩,?_⟩,?_⟩,p33⟩
  · change s.regs.r10 + 1 = _
    rw [z.cursor,BitVec.ofNat_add]; rfl
  · change Value.trunc .d (Value.trunc .d s.regs.r9 &&& 63#64) = _
    rw [q.first,dwordPayload]
  · change s.regs.r8 + s.regs.r10 = _
    rw [z.cursor,q.width,BitVec.ofNat_add,BitVec.add_comm]

def appendLog (p : Buffers) : List Event :=
  [⟨p.entry + 117, 3, []⟩,
   ⟨p.entry + 120, 3, []⟩,
   ⟨p.entry + 123, 2, []⟩]

theorem appendOctet (e : Loaded load a) {xs : List Address} {k v : Address} {i stop : Nat}
    (q : Accumulating a xs k i stop (v <<< (8 : Nat)) s) (p37 : At a s 117)
    (byte : s.regs.rcx = (octet a i).zeroExtend 64) :
    ∃ t, Runs a (appendLog (buffers a)) s t ∧
      Accumulating a xs k (i+1) stop (appendByte v (octet a i)) t ∧ At a t 103 := by
  have z := q.partialValue.reading
  have h := z.fixed
  have c := h.base
  let u38 := op4909c9 s
  have r37 := site33 e p37
  have p38 : At a u38 120 := by
    refine ⟨?_,p37.live,p37.frame⟩
    change s.rip + 3 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  let u39 := op49ffc2 u38
  have r38 := site34 e p38
  have p39 : At a u39 123 := by
    refine ⟨?_,p38.live,p38.frame⟩
    change u38.rip + 3 = _
    rw [p38.pc,BitVec.add_assoc]
    rfl
  have pre := r37.append (r38)
  have valid : canonical (u39.rip+2+(-22)) = true := by
    rw [p39.pc,BitVec.add_assoc,BitVec.add_assoc]
    exact canonicalAt e (i := 103) (by decide)
  have run := pre.append (site35 e p39 valid)
  rw [show op49ffc2 u38 = u39 from rfl] at run
  refine ⟨opebea u39,?_,⟨⟨⟨⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,h.words,h.state,h.packet,h.output,h.stop,h.src,h.ptr,h.mask⟩,?_⟩,?_⟩,q.bound⟩,?_,c.live,c.frame⟩
  · simpa only [appendLog,observe,List.cons_append,List.nil_append,p37.pc,p38.pc,p39.pc] using run
  · change s.regs.r10 + 1 = _
    rw [z.cursor,BitVec.ofNat_add]; rfl
  · change s.regs.r9 ||| s.regs.rcx = _
    rw [q.partialValue.result,byte]; rfl
  · change u39.rip + 2 + (-22) = _
    rw [p39.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl

end Quic.FrameNewCid.X86_64
