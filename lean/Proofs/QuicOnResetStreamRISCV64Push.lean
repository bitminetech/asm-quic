import Proofs.QuicOnResetStreamRISCV64Saving
import Proofs.QuicOnResetStreamSaving

noncomputable section
namespace Quic.OnResetStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem reg2 {v : Address} (h : HasWord s 2 v) : reg s .x2 = v := by
  change s.regs.get? .x2 = some v at h
  simp [reg,h]

theorem validReg (n : Nat) (h : n ∈ [1,2,5,6,7,8,9,10,11,12,13,14,15,18,19,20,21,22,23,24,25,26,27,28,29,31]) :
    ValidReg n := by simpa [ValidReg] using h

theorem initial_reg (e : Loaded load a) (j : Register) [Inhabited (RegisterType j)]
    (mem : j ∈ [.x2,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31]) :
    a.initial.regs.get? j = some (reg a.initial j) := by
  have known := e.registers j mem
  unfold reg
  cases h : a.initial.regs.get? j <;> simp_all

def pushLog (p : Buffers) : List Event :=
  [⟨p.entry + 0, 4, []⟩,
   ⟨p.entry + 2, 2, [(.write, frameBase p + 0, 8)]⟩,
   ⟨p.entry + 4, 4, [(.write, frameBase p + 8, 8)]⟩,
   ⟨p.entry + 6, 2, [(.write, frameBase p + 16, 8)]⟩,
   ⟨p.entry + 8, 4, [(.write, frameBase p + 24, 8)]⟩,
   ⟨p.entry + 10, 2, [(.write, frameBase p + 32, 8)]⟩,
   ⟨p.entry + 12, 4, [(.write, frameBase p + 40, 8)]⟩,
   ⟨p.entry + 14, 2, [(.write, frameBase p + 48, 8)]⟩,
   ⟨p.entry + 16, 4, [(.write, frameBase p + 56, 8)]⟩,
   ⟨p.entry + 18, 2, [(.write, frameBase p + 64, 8)]⟩,
   ⟨p.entry + 20, 4, [(.write, frameBase p + 72, 8)]⟩,
   ⟨p.entry + 22, 2, [(.write, frameBase p + 80, 8)]⟩,
   ⟨p.entry + 24, 4, [(.write, frameBase p + 88, 8)]⟩,
   ⟨p.entry + 26, 2, [(.write, frameBase p + 96, 8)]⟩]

structure Pushed (a : Invocation) (s : RAMMachine) (i pc : Nat) : Prop where
  pc : s.regs.get? .PC = some (address (buffers a).entry pc)
  frame : Framed a s
  saving : SavingAt a 0 i s
  sp : HasWord s 2 (frameBase (buffers a))
  kept : ∀ j, j ≠ Register.PC → j ≠ .nextPC → j ≠ .x2 → s.regs.get? j = a.initial.regs.get? j

theorem push_start (e : Loaded load a) :
    ∃ t, Runs a [⟨(buffers a).entry + 0,4,[]⟩] a.initial t ∧ Pushed a t 0 2 := by
  have p : At (a := a) load a.initial 0 := ⟨by simpa [address,← e.located.entry] using e.pc,.start a⟩
  have sp : HasWord a.initial 2 (buffers a).sp := e.stack
  let t := regStep load.actualEntry 0 a.initial 2 (frameBase (buffers a))
  obtain ⟨run,n⟩ := one_addi e p (by decide) (src := 2) (dst := 2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall]) _ sp (-112) rfl
  have next : At (a := a) load t 2 := by
    have eq : (buffers a).sp + sign_extend (m := 64) (-112 : BitVec 12) =
        frameBase (buffers a) := by rw [frameBase,BitVec.sub_eq_add_neg]; rfl
    rw [eq] at run n
    exact n
  refine ⟨t,?_,by rw [e.entry]; exact next.pc,(Framed.start a).mem next.frame rfl,
    Saving.start _ _ _ _ _,word_set (validReg _ (by decide)) _,?_⟩
  · rw [e.entry]
    have eq : (buffers a).sp + sign_extend (m := 64) (-112 : BitVec 12) =
        frameBase (buffers a) := by rw [frameBase,BitVec.sub_eq_add_neg]; rfl
    rw [eq] at run
    simp only [observe,e.width] at run
    exact run
  · intro j pc nx sp
    change j ≠ xreg 2 at sp
    unfold t regStep stage
    rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ sp,read_put_other _ _ _ _ nx]

theorem push_word (e : Loaded load a) {i off src : Nat} (c : Pushed a s i off)
    (hi : i < (saved a).length) (site : off ∈ rvSites)
    (valid : ValidReg src) (has : HasWord s src (saved a)[i]!) (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) =
      .STORE (imm,r (BitVec.ofNat 5 src),r 2,8))
    (offset : sign_extend (m := 64) imm = BitVec.ofNat 64 (8 * i))
    (seen : observe (address load.actualEntry off) off s =
      ⟨address (buffers a).entry off,if decide (off % 4 = 0) then 4 else 2,
        [(.write,frameBase (buffers a) + BitVec.ofNat 64 (8 * i),8)]⟩) :
    ∃ t, Runs a [⟨address (buffers a).entry off,if decide (off % 4 = 0) then 4 else 2,
        [(.write,frameBase (buffers a) + BitVec.ofNat 64 (8 * i),8)]⟩] s t ∧
      Pushed a t (i+1) (off + instructionWidth off) := by
  have p : At (a := a) load s off := ⟨by rw [← e.entry]; exact c.pc,c.frame.1⟩
  have cell := save_cell e i hi
  let v := saveBase (buffers a) + BitVec.ofNat 64 (8 * i)
  have allow : canWrite (buffers a) v 8 := ⟨.inr (.inr rfl),cell.aligned,.inr (.inr cell.write)⟩
  let u := storeStep load.actualEntry off s (a.physical v) 8 ((saved a)[i]!.setWidth (8*8))
  obtain ⟨run,n⟩ := one_store8 e p site (.inr (validReg _ (by decide))) (.inr valid)
    _ _ v c.sp has imm encoding (by rw [offset]; rfl) allow cell.aligned
  obtain ⟨frame,mem⟩ := store_at e c.frame n.frame allow (off := off) (w := (saved a)[i]!) rfl
  rw [seen] at run
  refine ⟨u,run,by rw [e.entry]; exact n.pc,frame,?_,c.sp.storeKeep,?_⟩
  · unfold SavingAt
    rw [mem]
    exact c.saving.step e.geometry rfl (save_address e) cell hi hi (by intros; omega)
  · intro j pc nx sp
    unfold u storeStep stage
    rw [read_put_other _ _ _ _ pc,patch_regs,read_put_other _ _ _ _ nx,c.kept j pc nx sp]

theorem push_all (e : Loaded load a) :
    ∃ t, Runs a (pushLog (buffers a)) a.initial t ∧ Pushed a t 13 28 := by
  obtain ⟨s0,r0,c0⟩ := push_start e
  have v0 : HasWord s0 1 (saved a)[0]! := by
    change s0.regs.get? .x1 = some (reg a.initial .x1)
    rw [c0.kept _ (by decide) (by decide) (by decide)]
    simp [reg,e.returning]
  obtain ⟨s1,r1,n1⟩ := push_word e c0 (by simp [saved]) (by decide) (validReg _ (by decide))
    v0 0 rfl rfl (by simp only [observe,e.width,reg2 c0.sp,e.entry,BitVec.add_zero]; rw [show BitVec.ofNat 64 (8 * 0) = 0#64 by rfl, BitVec.add_zero]; rfl)
  have c1 : Pushed a s1 1 4 := n1
  have v1 : HasWord s1 8 (saved a)[1]! := by
    change s1.regs.get? .x8 = some (reg a.initial .x8)
    rw [c1.kept _ (by decide) (by decide) (by decide)]
    exact initial_reg e .x8 (by decide)
  obtain ⟨s2,r2,n2⟩ := push_word e c1 (by simp [saved]) (by decide) (validReg _ (by decide))
    v1 8 rfl rfl (by simp only [observe,e.width,reg2 c1.sp,e.entry,BitVec.add_zero]; rfl)
  have c2 : Pushed a s2 2 6 := n2
  have v2 : HasWord s2 9 (saved a)[2]! := by
    change s2.regs.get? .x9 = some (reg a.initial .x9)
    rw [c2.kept _ (by decide) (by decide) (by decide)]
    exact initial_reg e .x9 (by decide)
  obtain ⟨s3,r3,n3⟩ := push_word e c2 (by simp [saved]) (by decide) (validReg _ (by decide))
    v2 16 rfl rfl (by simp only [observe,e.width,reg2 c2.sp,e.entry,BitVec.add_zero]; rfl)
  have c3 : Pushed a s3 3 8 := n3
  have v3 : HasWord s3 18 (saved a)[3]! := by
    change s3.regs.get? .x18 = some (reg a.initial .x18)
    rw [c3.kept _ (by decide) (by decide) (by decide)]
    exact initial_reg e .x18 (by decide)
  obtain ⟨s4,r4,n4⟩ := push_word e c3 (by simp [saved]) (by decide) (validReg _ (by decide))
    v3 24 rfl rfl (by simp only [observe,e.width,reg2 c3.sp,e.entry,BitVec.add_zero]; rfl)
  have c4 : Pushed a s4 4 10 := n4
  have v4 : HasWord s4 19 (saved a)[4]! := by
    change s4.regs.get? .x19 = some (reg a.initial .x19)
    rw [c4.kept _ (by decide) (by decide) (by decide)]
    exact initial_reg e .x19 (by decide)
  obtain ⟨s5,r5,n5⟩ := push_word e c4 (by simp [saved]) (by decide) (validReg _ (by decide))
    v4 32 rfl rfl (by simp only [observe,e.width,reg2 c4.sp,e.entry,BitVec.add_zero]; rfl)
  have c5 : Pushed a s5 5 12 := n5
  have v5 : HasWord s5 20 (saved a)[5]! := by
    change s5.regs.get? .x20 = some (reg a.initial .x20)
    rw [c5.kept _ (by decide) (by decide) (by decide)]
    exact initial_reg e .x20 (by decide)
  obtain ⟨s6,r6,n6⟩ := push_word e c5 (by simp [saved]) (by decide) (validReg _ (by decide))
    v5 40 rfl rfl (by simp only [observe,e.width,reg2 c5.sp,e.entry,BitVec.add_zero]; rfl)
  have c6 : Pushed a s6 6 14 := n6
  have v6 : HasWord s6 21 (saved a)[6]! := by
    change s6.regs.get? .x21 = some (reg a.initial .x21)
    rw [c6.kept _ (by decide) (by decide) (by decide)]
    exact initial_reg e .x21 (by decide)
  obtain ⟨s7,r7,n7⟩ := push_word e c6 (by simp [saved]) (by decide) (validReg _ (by decide))
    v6 48 rfl rfl (by simp only [observe,e.width,reg2 c6.sp,e.entry,BitVec.add_zero]; rfl)
  have c7 : Pushed a s7 7 16 := n7
  have v7 : HasWord s7 22 (saved a)[7]! := by
    change s7.regs.get? .x22 = some (reg a.initial .x22)
    rw [c7.kept _ (by decide) (by decide) (by decide)]
    exact initial_reg e .x22 (by decide)
  obtain ⟨s8,r8,n8⟩ := push_word e c7 (by simp [saved]) (by decide) (validReg _ (by decide))
    v7 56 rfl rfl (by simp only [observe,e.width,reg2 c7.sp,e.entry,BitVec.add_zero]; rfl)
  have c8 : Pushed a s8 8 18 := n8
  have v8 : HasWord s8 23 (saved a)[8]! := by
    change s8.regs.get? .x23 = some (reg a.initial .x23)
    rw [c8.kept _ (by decide) (by decide) (by decide)]
    exact initial_reg e .x23 (by decide)
  obtain ⟨s9,r9,n9⟩ := push_word e c8 (by simp [saved]) (by decide) (validReg _ (by decide))
    v8 64 rfl rfl (by simp only [observe,e.width,reg2 c8.sp,e.entry,BitVec.add_zero]; rfl)
  have c9 : Pushed a s9 9 20 := n9
  have v9 : HasWord s9 24 (saved a)[9]! := by
    change s9.regs.get? .x24 = some (reg a.initial .x24)
    rw [c9.kept _ (by decide) (by decide) (by decide)]
    exact initial_reg e .x24 (by decide)
  obtain ⟨s10,r10,n10⟩ := push_word e c9 (by simp [saved]) (by decide) (validReg _ (by decide))
    v9 72 rfl rfl (by simp only [observe,e.width,reg2 c9.sp,e.entry,BitVec.add_zero]; rfl)
  have c10 : Pushed a s10 10 22 := n10
  have v10 : HasWord s10 25 (saved a)[10]! := by
    change s10.regs.get? .x25 = some (reg a.initial .x25)
    rw [c10.kept _ (by decide) (by decide) (by decide)]
    exact initial_reg e .x25 (by decide)
  obtain ⟨s11,r11,n11⟩ := push_word e c10 (by simp [saved]) (by decide) (validReg _ (by decide))
    v10 80 rfl rfl (by simp only [observe,e.width,reg2 c10.sp,e.entry,BitVec.add_zero]; rfl)
  have c11 : Pushed a s11 11 24 := n11
  have v11 : HasWord s11 26 (saved a)[11]! := by
    change s11.regs.get? .x26 = some (reg a.initial .x26)
    rw [c11.kept _ (by decide) (by decide) (by decide)]
    exact initial_reg e .x26 (by decide)
  obtain ⟨s12,r12,n12⟩ := push_word e c11 (by simp [saved]) (by decide) (validReg _ (by decide))
    v11 88 rfl rfl (by simp only [observe,e.width,reg2 c11.sp,e.entry,BitVec.add_zero]; rfl)
  have c12 : Pushed a s12 12 26 := n12
  have v12 : HasWord s12 27 (saved a)[12]! := by
    change s12.regs.get? .x27 = some (reg a.initial .x27)
    rw [c12.kept _ (by decide) (by decide) (by decide)]
    exact initial_reg e .x27 (by decide)
  obtain ⟨s13,r13,n13⟩ := push_word e c12 (by simp [saved]) (by decide) (validReg _ (by decide))
    v12 96 rfl rfl (by simp only [observe,e.width,reg2 c12.sp,e.entry,BitVec.add_zero]; rfl)
  have c13 : Pushed a s13 13 28 := n13
  exact ⟨s13,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12.append (r13))))))))))))),c13⟩

end Quic.OnResetStream.RISCV64
