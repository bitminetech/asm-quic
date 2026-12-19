import Proofs.QuicTPWriteRISCV64Resume

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

def enterLog (b : Buffers) (k : Fin 6) : List Event :=
  [⟨address b.entry (resumeOffset k + 0),fetchWidth (address b.entry (resumeOffset k + 0)) (resumeOffset k + 0),[]⟩,
   ⟨address b.entry (resumeOffset k + 4),fetchWidth (address b.entry (resumeOffset k + 4)) (resumeOffset k + 4),[(.read,field .linuxRV b 24,8)]⟩,
   ⟨address b.entry (resumeOffset k + 6),fetchWidth (address b.entry (resumeOffset k + 6)) (resumeOffset k + 6),[]⟩,
   ⟨address b.entry (resumeOffset k + 8),fetchWidth (address b.entry (resumeOffset k + 8)) (resumeOffset k + 8),[(.read,field .linuxRV b 32,8)]⟩]

def emitLog (b : Buffers) (k : Fin 6) (off n : Nat) :=
  enterLog b k ++ copyLog b (integerIndex k) (field .linuxRV b 40) off n

theorem enter (e : Loaded l a) (h : Reload .linuxRV a.b (bytes a s) key v off)
    (position : At (a := a) l s (resumeOffset k + 0)) (sp : HasWord s 2 (a.b.fp .linuxRV))
    (zero : HasWord s 10 0) (fit : off + (TPInt.encode key v).length ≤ 88) :
    ∃ t, Runs a (emitLog a.b k off (TPInt.encode key v).length) s t ∧
      Copied l a (integerIndex k) (field .linuxRV a.b 40) (TPInt.encode key v) off s t := by
  have g := e.geometry
  have cur : a.b.fp .linuxRV + 136 = field .linuxRV a.b 24 := by
    change _ = a.b.fp .linuxRV + 112 + 24
    rw [BitVec.add_assoc];rfl
  have out : a.b.fp .linuxRV + 144 = field .linuxRV a.b 32 := by
    change _ = a.b.fp .linuxRV + 112 + 32
    rw [BitVec.add_assoc];rfl
  have wire : a.b.fp .linuxRV + 152 = field .linuxRV a.b 40 := by
    change _ = a.b.fp .linuxRV + 112 + 40
    rw [BitVec.add_assoc];rfl
  have cut := one_branch e position (lhs := 10) (rhs := 0) (resumeSite0 k).1 .eq 4 0 0
    (.inr (validReg _ (by decide))) (.inl rfl) zero rfl (resumeEnc0 k) (resumeTo0 k _) (resumeEven0 k)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_true,if_true] at cut
  obtain ⟨r0,p1⟩ := cut
  let u1 := jumpStep l.actualEntry (resumeOffset k + 0) s (address l.actualEntry (resumeOffset k + 4))
  have f1 : Steady s u1 := (Steady.refl _).jump
  have m1 : bytes a u1 = bytes a s := jumpMem a s _ _ _
  have sp1 := f1.sp sp
  obtain ⟨r1,p2⟩ := one_load8 e p1 (resumeSite4 k).1 (src := 2) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp1 136 (resumeEnc4 k) _
    cur ⟨by decide,h.cursor.align,h.cursor.scope⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have read1 := (mappedWord h.cursor.fit m1).trans h.cursor.value
  rw [read1] at r1 p2
  let u2 := regStep l.actualEntry (resumeOffset k + 4) u1 10 (dest a.b off)
  rw [(resumeSite4 k).2] at p2
  change At (a := a) l u2 (resumeOffset k + 6) at p2
  have h2 : HasWord u2 10 (dest a.b off) := word_set (validReg _ (by decide)) _
  have f2 : Steady s u2 := f1.move (by simp [ScratchRegister,xreg])
  have m2 : bytes a u2 = bytes a s := (moveMem a u1 _ _ _ _).trans m1
  have sp2 := f2.sp sp
  obtain ⟨r2,p3⟩ := one_addi e p2 (resumeSite6 k).1 (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ sp2 152 (resumeEnc6 k)
  change a.b.fp .linuxRV + sign_extend (m := 64) (152 : BitVec 12) = field .linuxRV a.b 40 at wire
  rw [wire] at r2 p3
  let u3 := regStep l.actualEntry (resumeOffset k + 6) u2 11 (field .linuxRV a.b 40)
  rw [(resumeSite6 k).2] at p3
  change At (a := a) l u3 (resumeOffset k + 8) at p3
  have h3 : HasWord u3 11 (field .linuxRV a.b 40) := word_set (validReg _ (by decide)) _
  have f3 : Steady s u3 := f2.move (by simp [ScratchRegister,xreg])
  have m3 : bytes a u3 = bytes a s := (moveMem a u2 _ _ _ _).trans m2
  have sp3 := f3.sp sp
  obtain ⟨r3,p4⟩ := one_load8 e p3 (resumeSite8 k).1 (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp3 144 (resumeEnc8 k) _
    out ⟨by decide,h.count.align,h.count.scope⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have read3 := (mappedWord h.count.fit m3).trans h.count.value
  rw [read3] at r3 p4
  let u4 := regStep l.actualEntry (resumeOffset k + 8) u3 12 (BitVec.ofNat 64 (TPInt.encode key v).length)
  rw [(resumeSite8 k).2] at p4
  change At (a := a) l u4 (resumeOffset k + 10) at p4
  have h4 : HasWord u4 12 (BitVec.ofNat 64 (TPInt.encode key v).length) := word_set (validReg _ (by decide)) _
  have f4 : Steady s u4 := f3.move (by simp [ScratchRegister,xreg])
  have m4 : bytes a u4 = bytes a s := (moveMem a u3 _ _ _ _).trans m3
  have q : Three u4 (dest a.b off) (field .linuxRV a.b 40) (BitVec.ofNat 64 (TPInt.encode key v).length) :=
    ⟨(h2.regKeep (by decide)).regKeep (by decide),h3.regKeep (by decide),h4⟩
  have run := r0.append (r1.append (r2.append r3))
  have baseSP (t : RAMMachine) (w : HasWord t 2 (a.b.fp .linuxRV)) : reg t .x2 = a.b.fp .linuxRV := by
    have q : t.regs.get? .x2 = some (a.b.fp .linuxRV) := w
    simp [reg,q]
  rw [atResume0,atResume4,atResume6,atResume8,baseSP _ sp1,baseSP _ sp3,cur,out] at run
  have path : Runs a (enterLog a.b k) s u4 := by
    rw [enterLog,e.located.entry]
    exact run
  rw [resumeCopy] at p4
  have wireData := h.wire
  rw [← m4] at wireData
  obtain ⟨u,run2,c⟩ := copyBytes e wireData fit p4 q.dst q.src q.left (f4.sp sp)
  have data := c.data
  rw [m4] at data
  exact ⟨u,path.append run2,c.pc,data,c.dst,c.sp,fun j hj => (c.kept j hj).trans (f4 j hj)⟩

end Quic.TPWrite.RISCV64
