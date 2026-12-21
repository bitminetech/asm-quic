import Proofs.QuicConnTellRISCV64Ready

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

theorem HasWord.jump {k off : Nat} {base v : Address} {dest : Address} (h : HasWord s k v) :
    HasWord (jumpStep base off s dest) k v :=
  jump_keeps h (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)

theorem epilogue {origin : RAMMachine} (e : Loaded l a) (h : Ready (origin := origin) l a s) (c : Children RAMMachine)
    {status : Address} (result : HasWord s 10 status) :
    ∃ t, Route engine .linuxRV a.b c ((restoreLog a.b).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 status ∧ bytes a t = bytes a s := by
  have g := e.geometry
  have p0 := h.pc
  have sp0 := h.sp
  have m0 : mappedBytes (mapping a s) (cell .linuxRV a.b 0) 8 = reg a.initial .x1 := by
    rw [mappedWord (g.frameFit (d := 0) (by decide)) (show bytes a s = bytes a s from bytes_mem_congr rfl)]
    exact h.bank.value 0 _ (by simp [saved])
  have init0 : a.initial.regs.get? .x1 = some (reg a.initial .x1) := by
    have live : (a.initial.regs.get? .x1).isSome := by rw [e.returning];rfl
    unfold reg
    cases eq : a.initial.regs.get? .x1 <;> simp [eq] at live ⊢
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 2) (dst := 1) (by decide +kernel)
    (atExit1 s (e.controls _ p0.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp0 0 rfl
    (cell .linuxRV a.b 0) rfl
    ⟨by decide,(wordSlot g (d := 0) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inr (.inr (g.frameRead (d := 0) (by decide) (by decide)))))⟩
    (.inr (by rw [m0];exact init0))
  rw [m0] at r0 p1
  let u1 := regStep l.actualEntry 506 s 1 (reg a.initial .x1)
  change At (origin := origin) (a := a) l u1 508 at p1
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := sp0.regKeep (by decide)
  have m1 : mappedBytes (mapping a u1) (cell .linuxRV a.b 8) 8 = reg a.initial .x8 := by
    rw [mappedWord (g.frameFit (d := 8) (by decide)) (show bytes a u1 = bytes a s from bytes_mem_congr rfl)]
    exact h.bank.value 8 _ (by simp [saved])
  have init1 : a.initial.regs.get? .x8 = some (reg a.initial .x8) := by
    have live : (a.initial.regs.get? .x8).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x8 <;> simp [eq] at live ⊢
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 2) (dst := 8) (by decide +kernel)
    (atExit2 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp1 8 rfl
    (cell .linuxRV a.b 8) rfl
    ⟨by decide,(wordSlot g (d := 8) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inr (.inr (g.frameRead (d := 8) (by decide) (by decide)))))⟩
    (.inr (by rw [m1];exact init1))
  rw [m1] at r1 p2
  let u2 := regStep l.actualEntry 508 u1 8 (reg a.initial .x8)
  change At (origin := origin) (a := a) l u2 510 at p2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.regKeep (by decide)
  have m2 : mappedBytes (mapping a u2) (cell .linuxRV a.b 16) 8 = reg a.initial .x9 := by
    rw [mappedWord (g.frameFit (d := 16) (by decide)) (show bytes a u2 = bytes a s from bytes_mem_congr rfl)]
    exact h.bank.value 16 _ (by simp [saved])
  have init2 : a.initial.regs.get? .x9 = some (reg a.initial .x9) := by
    have live : (a.initial.regs.get? .x9).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x9 <;> simp [eq] at live ⊢
  obtain ⟨r2,p3⟩ := one_load8 e p2 (src := 2) (dst := 9) (by decide +kernel)
    (atExit3 u2 (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp2 16 rfl
    (cell .linuxRV a.b 16) rfl
    ⟨by decide,(wordSlot g (d := 16) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inr (.inr (g.frameRead (d := 16) (by decide) (by decide)))))⟩
    (.inr (by rw [m2];exact init2))
  rw [m2] at r2 p3
  let u3 := regStep l.actualEntry 510 u2 9 (reg a.initial .x9)
  change At (origin := origin) (a := a) l u3 512 at p3
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := sp2.regKeep (by decide)
  have m3 : mappedBytes (mapping a u3) (cell .linuxRV a.b 24) 8 = reg a.initial .x18 := by
    rw [mappedWord (g.frameFit (d := 24) (by decide)) (show bytes a u3 = bytes a s from bytes_mem_congr rfl)]
    exact h.bank.value 24 _ (by simp [saved])
  have init3 : a.initial.regs.get? .x18 = some (reg a.initial .x18) := by
    have live : (a.initial.regs.get? .x18).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x18 <;> simp [eq] at live ⊢
  obtain ⟨r3,p4⟩ := one_load8 e p3 (src := 2) (dst := 18) (by decide +kernel)
    (atExit4 u3 (e.controls _ p3.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp3 24 rfl
    (cell .linuxRV a.b 24) rfl
    ⟨by decide,(wordSlot g (d := 24) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inr (.inr (g.frameRead (d := 24) (by decide) (by decide)))))⟩
    (.inr (by rw [m3];exact init3))
  rw [m3] at r3 p4
  let u4 := regStep l.actualEntry 512 u3 18 (reg a.initial .x18)
  change At (origin := origin) (a := a) l u4 514 at p4
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := sp3.regKeep (by decide)
  have m4 : mappedBytes (mapping a u4) (cell .linuxRV a.b 32) 8 = reg a.initial .x19 := by
    rw [mappedWord (g.frameFit (d := 32) (by decide)) (show bytes a u4 = bytes a s from bytes_mem_congr rfl)]
    exact h.bank.value 32 _ (by simp [saved])
  have init4 : a.initial.regs.get? .x19 = some (reg a.initial .x19) := by
    have live : (a.initial.regs.get? .x19).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x19 <;> simp [eq] at live ⊢
  obtain ⟨r4,p5⟩ := one_load8 e p4 (src := 2) (dst := 19) (by decide +kernel)
    (atExit5 u4 (e.controls _ p4.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp4 32 rfl
    (cell .linuxRV a.b 32) rfl
    ⟨by decide,(wordSlot g (d := 32) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inr (.inr (g.frameRead (d := 32) (by decide) (by decide)))))⟩
    (.inr (by rw [m4];exact init4))
  rw [m4] at r4 p5
  let u5 := regStep l.actualEntry 514 u4 19 (reg a.initial .x19)
  change At (origin := origin) (a := a) l u5 516 at p5
  have sp5 : HasWord u5 2 (a.b.fp .linuxRV) := sp4.regKeep (by decide)
  have m5 : mappedBytes (mapping a u5) (cell .linuxRV a.b 40) 8 = reg a.initial .x20 := by
    rw [mappedWord (g.frameFit (d := 40) (by decide)) (show bytes a u5 = bytes a s from bytes_mem_congr rfl)]
    exact h.bank.value 40 _ (by simp [saved])
  have init5 : a.initial.regs.get? .x20 = some (reg a.initial .x20) := by
    have live : (a.initial.regs.get? .x20).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x20 <;> simp [eq] at live ⊢
  obtain ⟨r5,p6⟩ := one_load8 e p5 (src := 2) (dst := 20) (by decide +kernel)
    (atExit6 u5 (e.controls _ p5.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp5 40 rfl
    (cell .linuxRV a.b 40) rfl
    ⟨by decide,(wordSlot g (d := 40) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inr (.inr (g.frameRead (d := 40) (by decide) (by decide)))))⟩
    (.inr (by rw [m5];exact init5))
  rw [m5] at r5 p6
  let u6 := regStep l.actualEntry 516 u5 20 (reg a.initial .x20)
  change At (origin := origin) (a := a) l u6 518 at p6
  have sp6 : HasWord u6 2 (a.b.fp .linuxRV) := sp5.regKeep (by decide)
  have m6 : mappedBytes (mapping a u6) (cell .linuxRV a.b 48) 8 = reg a.initial .x21 := by
    rw [mappedWord (g.frameFit (d := 48) (by decide)) (show bytes a u6 = bytes a s from bytes_mem_congr rfl)]
    exact h.bank.value 48 _ (by simp [saved])
  have init6 : a.initial.regs.get? .x21 = some (reg a.initial .x21) := by
    have live : (a.initial.regs.get? .x21).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x21 <;> simp [eq] at live ⊢
  obtain ⟨r6,p7⟩ := one_load8 e p6 (src := 2) (dst := 21) (by decide +kernel)
    (atExit7 u6 (e.controls _ p6.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp6 48 rfl
    (cell .linuxRV a.b 48) rfl
    ⟨by decide,(wordSlot g (d := 48) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inr (.inr (g.frameRead (d := 48) (by decide) (by decide)))))⟩
    (.inr (by rw [m6];exact init6))
  rw [m6] at r6 p7
  let u7 := regStep l.actualEntry 518 u6 21 (reg a.initial .x21)
  change At (origin := origin) (a := a) l u7 520 at p7
  have sp7 : HasWord u7 2 (a.b.fp .linuxRV) := sp6.regKeep (by decide)
  have m7 : mappedBytes (mapping a u7) (cell .linuxRV a.b 56) 8 = reg a.initial .x22 := by
    rw [mappedWord (g.frameFit (d := 56) (by decide)) (show bytes a u7 = bytes a s from bytes_mem_congr rfl)]
    exact h.bank.value 56 _ (by simp [saved])
  have init7 : a.initial.regs.get? .x22 = some (reg a.initial .x22) := by
    have live : (a.initial.regs.get? .x22).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x22 <;> simp [eq] at live ⊢
  obtain ⟨r7,p8⟩ := one_load8 e p7 (src := 2) (dst := 22) (by decide +kernel)
    (atExit8 u7 (e.controls _ p7.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp7 56 rfl
    (cell .linuxRV a.b 56) rfl
    ⟨by decide,(wordSlot g (d := 56) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inr (.inr (g.frameRead (d := 56) (by decide) (by decide)))))⟩
    (.inr (by rw [m7];exact init7))
  rw [m7] at r7 p8
  let u8 := regStep l.actualEntry 520 u7 22 (reg a.initial .x22)
  change At (origin := origin) (a := a) l u8 522 at p8
  have sp8 : HasWord u8 2 (a.b.fp .linuxRV) := sp7.regKeep (by decide)
  have m8 : mappedBytes (mapping a u8) (cell .linuxRV a.b 64) 8 = reg a.initial .x23 := by
    rw [mappedWord (g.frameFit (d := 64) (by decide)) (show bytes a u8 = bytes a s from bytes_mem_congr rfl)]
    exact h.bank.value 64 _ (by simp [saved])
  have init8 : a.initial.regs.get? .x23 = some (reg a.initial .x23) := by
    have live : (a.initial.regs.get? .x23).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x23 <;> simp [eq] at live ⊢
  obtain ⟨r8,p9⟩ := one_load8 e p8 (src := 2) (dst := 23) (by decide +kernel)
    (atExit9 u8 (e.controls _ p8.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp8 64 rfl
    (cell .linuxRV a.b 64) rfl
    ⟨by decide,(wordSlot g (d := 64) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inr (.inr (g.frameRead (d := 64) (by decide) (by decide)))))⟩
    (.inr (by rw [m8];exact init8))
  rw [m8] at r8 p9
  let u9 := regStep l.actualEntry 522 u8 23 (reg a.initial .x23)
  change At (origin := origin) (a := a) l u9 524 at p9
  have sp9 : HasWord u9 2 (a.b.fp .linuxRV) := sp8.regKeep (by decide)
  have m9 : mappedBytes (mapping a u9) (cell .linuxRV a.b 72) 8 = reg a.initial .x24 := by
    rw [mappedWord (g.frameFit (d := 72) (by decide)) (show bytes a u9 = bytes a s from bytes_mem_congr rfl)]
    exact h.bank.value 72 _ (by simp [saved])
  have init9 : a.initial.regs.get? .x24 = some (reg a.initial .x24) := by
    have live : (a.initial.regs.get? .x24).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x24 <;> simp [eq] at live ⊢
  obtain ⟨r9,p10⟩ := one_load8 e p9 (src := 2) (dst := 24) (by decide +kernel)
    (atExit10 u9 (e.controls _ p9.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp9 72 rfl
    (cell .linuxRV a.b 72) rfl
    ⟨by decide,(wordSlot g (d := 72) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inr (.inr (g.frameRead (d := 72) (by decide) (by decide)))))⟩
    (.inr (by rw [m9];exact init9))
  rw [m9] at r9 p10
  let u10 := regStep l.actualEntry 524 u9 24 (reg a.initial .x24)
  change At (origin := origin) (a := a) l u10 526 at p10
  have sp10 : HasWord u10 2 (a.b.fp .linuxRV) := sp9.regKeep (by decide)
  have m10 : mappedBytes (mapping a u10) (cell .linuxRV a.b 80) 8 = reg a.initial .x25 := by
    rw [mappedWord (g.frameFit (d := 80) (by decide)) (show bytes a u10 = bytes a s from bytes_mem_congr rfl)]
    exact h.bank.value 80 _ (by simp [saved])
  have init10 : a.initial.regs.get? .x25 = some (reg a.initial .x25) := by
    have live : (a.initial.regs.get? .x25).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x25 <;> simp [eq] at live ⊢
  obtain ⟨r10,p11⟩ := one_load8 e p10 (src := 2) (dst := 25) (by decide +kernel)
    (atExit11 u10 (e.controls _ p10.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp10 80 rfl
    (cell .linuxRV a.b 80) rfl
    ⟨by decide,(wordSlot g (d := 80) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inr (.inr (g.frameRead (d := 80) (by decide) (by decide)))))⟩
    (.inr (by rw [m10];exact init10))
  rw [m10] at r10 p11
  let u11 := regStep l.actualEntry 526 u10 25 (reg a.initial .x25)
  change At (origin := origin) (a := a) l u11 528 at p11
  have sp11 : HasWord u11 2 (a.b.fp .linuxRV) := sp10.regKeep (by decide)
  have m11 : mappedBytes (mapping a u11) (cell .linuxRV a.b 88) 8 = reg a.initial .x26 := by
    rw [mappedWord (g.frameFit (d := 88) (by decide)) (show bytes a u11 = bytes a s from bytes_mem_congr rfl)]
    exact h.bank.value 88 _ (by simp [saved])
  have init11 : a.initial.regs.get? .x26 = some (reg a.initial .x26) := by
    have live : (a.initial.regs.get? .x26).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x26 <;> simp [eq] at live ⊢
  obtain ⟨r11,p12⟩ := one_load8 e p11 (src := 2) (dst := 26) (by decide +kernel)
    (atExit12 u11 (e.controls _ p11.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp11 88 rfl
    (cell .linuxRV a.b 88) rfl
    ⟨by decide,(wordSlot g (d := 88) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inr (.inr (g.frameRead (d := 88) (by decide) (by decide)))))⟩
    (.inr (by rw [m11];exact init11))
  rw [m11] at r11 p12
  let u12 := regStep l.actualEntry 528 u11 26 (reg a.initial .x26)
  change At (origin := origin) (a := a) l u12 530 at p12
  have sp12 : HasWord u12 2 (a.b.fp .linuxRV) := sp11.regKeep (by decide)
  have m12 : mappedBytes (mapping a u12) (cell .linuxRV a.b 96) 8 = reg a.initial .x27 := by
    rw [mappedWord (g.frameFit (d := 96) (by decide)) (show bytes a u12 = bytes a s from bytes_mem_congr rfl)]
    exact h.bank.value 96 _ (by simp [saved])
  have init12 : a.initial.regs.get? .x27 = some (reg a.initial .x27) := by
    have live : (a.initial.regs.get? .x27).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x27 <;> simp [eq] at live ⊢
  obtain ⟨r12,p13⟩ := one_load8 e p12 (src := 2) (dst := 27) (by decide +kernel)
    (atExit13 u12 (e.controls _ p12.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp12 96 rfl
    (cell .linuxRV a.b 96) rfl
    ⟨by decide,(wordSlot g (d := 96) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inr (.inr (g.frameRead (d := 96) (by decide) (by decide)))))⟩
    (.inr (by rw [m12];exact init12))
  rw [m12] at r12 p13
  let u13 := regStep l.actualEntry 530 u12 27 (reg a.initial .x27)
  change At (origin := origin) (a := a) l u13 532 at p13
  have sp13 : HasWord u13 2 (a.b.fp .linuxRV) := sp12.regKeep (by decide)
  obtain ⟨r13,p14⟩ := one_addi e p13 (src := 2) (dst := 2) (by decide +kernel)
    (atExit14 u13 (e.controls _ p13.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall])
    _ sp13 176 rfl
  have back : a.b.fp .linuxRV + sign_extend (m := 64) (176 : BitVec 12) = a.b.sp :=
    restoreSP .linuxRV _
  rw [back] at r13 p14
  let u14 := regStep l.actualEntry 532 u13 2 a.b.sp
  change At (origin := origin) (a := a) l u14 534 at p14
  have ret : HasWord u14 1 (reg a.initial .x1) := by
    iterate 13 apply HasWord.regKeep _ (by decide)
    exact word_set (validReg _ (by decide)) _
  have link : u14.regs.get? .x1 = some (continuation l) := by
    rw [← e.located.returning,← e.returning,init0]
    exact ret
  obtain ⟨r14,pc,f⟩ := one_return e p14 (by decide +kernel)
    (atExit15 u14 (e.controls _ p14.frame).2.1) link rfl
  let u15 := jumpStep l.actualEntry 534 u14 (continuation l)
  have run := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12.append (r13.append (r14))))))))))))))
  have steps : Runs a (restoreLog a.b) s u15 := by
    rw [restoreLog,e.located.entry,show cell .linuxRV a.b 0 = a.b.fp .linuxRV by simp [cell]]
    simp only [observe,reg2 sp0,reg2 sp1,reg2 sp2,reg2 sp3,reg2 sp4,reg2 sp5,reg2 sp6,reg2 sp7,reg2 sp8,reg2 sp9,reg2 sp10,reg2 sp11,reg2 sp12] at run
    exact run
  have out : HasWord u15 10 status := by
    apply HasWord.jump
    iterate 14 apply HasWord.regKeep _ (by decide)
    exact result
  have keep : ∀ r, ¬ volatileReg r → a.initial.regs.get? r = u15.regs.get? r := by
    intro r nr
    by_cases allow : duringCall r
    · rcases allow with bad|known
      · exact (nr bad).elim
      simp only [List.mem_cons,List.not_mem_nil,or_false] at known
      rcases known with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [init0]
        exact (show HasWord u15 1 (reg a.initial .x1) from ret.jump).symm
      · rw [e.stack]
        have prior : HasWord u14 2 a.b.sp := word_set (validReg _ (by decide)) _
        exact (show HasWord u15 2 a.b.sp from prior.jump).symm
      · rw [init1]
        symm
        change HasWord u15 8 (reg a.initial .x8)
        apply HasWord.jump
        iterate 12 apply HasWord.regKeep _ (by decide)
        exact word_set (validReg _ (by decide)) _
      · rw [init2]
        symm
        change HasWord u15 9 (reg a.initial .x9)
        apply HasWord.jump
        iterate 11 apply HasWord.regKeep _ (by decide)
        exact word_set (validReg _ (by decide)) _
      · rw [init3]
        symm
        change HasWord u15 18 (reg a.initial .x18)
        apply HasWord.jump
        iterate 10 apply HasWord.regKeep _ (by decide)
        exact word_set (validReg _ (by decide)) _
      · rw [init4]
        symm
        change HasWord u15 19 (reg a.initial .x19)
        apply HasWord.jump
        iterate 9 apply HasWord.regKeep _ (by decide)
        exact word_set (validReg _ (by decide)) _
      · rw [init5]
        symm
        change HasWord u15 20 (reg a.initial .x20)
        apply HasWord.jump
        iterate 8 apply HasWord.regKeep _ (by decide)
        exact word_set (validReg _ (by decide)) _
      · rw [init6]
        symm
        change HasWord u15 21 (reg a.initial .x21)
        apply HasWord.jump
        iterate 7 apply HasWord.regKeep _ (by decide)
        exact word_set (validReg _ (by decide)) _
      · rw [init7]
        symm
        change HasWord u15 22 (reg a.initial .x22)
        apply HasWord.jump
        iterate 6 apply HasWord.regKeep _ (by decide)
        exact word_set (validReg _ (by decide)) _
      · rw [init8]
        symm
        change HasWord u15 23 (reg a.initial .x23)
        apply HasWord.jump
        iterate 5 apply HasWord.regKeep _ (by decide)
        exact word_set (validReg _ (by decide)) _
      · rw [init9]
        symm
        change HasWord u15 24 (reg a.initial .x24)
        apply HasWord.jump
        iterate 4 apply HasWord.regKeep _ (by decide)
        exact word_set (validReg _ (by decide)) _
      · rw [init10]
        symm
        change HasWord u15 25 (reg a.initial .x25)
        apply HasWord.jump
        iterate 3 apply HasWord.regKeep _ (by decide)
        exact word_set (validReg _ (by decide)) _
      · rw [init11]
        symm
        change HasWord u15 26 (reg a.initial .x26)
        apply HasWord.jump
        iterate 2 apply HasWord.regKeep _ (by decide)
        exact word_set (validReg _ (by decide)) _
      · rw [init12]
        symm
        change HasWord u15 27 (reg a.initial .x27)
        apply HasWord.jump
        iterate 1 apply HasWord.regKeep _ (by decide)
        exact word_set (validReg _ (by decide)) _
    exact f.regs _ allow
  exact ⟨u15,.block steps.path (restoreScope e),
    ⟨pc.trans (congrArg some e.located.returning.symm),keep,f.ram,f.retains⟩,out,bytes_mem_congr rfl⟩

end Quic.ConnTell.RISCV64
