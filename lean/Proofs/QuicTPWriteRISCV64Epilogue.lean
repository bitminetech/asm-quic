import Expected.QuicTPWriteRISCV64ABI
import Proofs.QuicTPWriteRISCV64Prologue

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

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

def restoreLog (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 440,fetchWidth (address b.entry 440) 440,[(.read,spill .linuxRV b 0,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 442,fetchWidth (address b.entry 442) 442,[(.read,spill .linuxRV b 8,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 444,fetchWidth (address b.entry 444) 444,[(.read,spill .linuxRV b 16,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 446,fetchWidth (address b.entry 446) 446,[(.read,spill .linuxRV b 24,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 448,fetchWidth (address b.entry 448) 448,[(.read,spill .linuxRV b 32,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 450,fetchWidth (address b.entry 450) 450,[(.read,spill .linuxRV b 40,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 452,fetchWidth (address b.entry 452) 452,[(.read,spill .linuxRV b 48,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 454,fetchWidth (address b.entry 454) 454,[(.read,spill .linuxRV b 56,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 456,fetchWidth (address b.entry 456) 456,[(.read,spill .linuxRV b 64,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 458,fetchWidth (address b.entry 458) 458,[(.read,spill .linuxRV b 72,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 460,fetchWidth (address b.entry 460) 460,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 462,fetchWidth (address b.entry 462) 462,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped .linuxRV a.b (restoreLog a.b) := by
  have g := e.geometry
  unfold restoreLog
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  have align := e.aligned
  have odd : (address a.b.entry 462).toNat % 4 = 2 := by
    simp only [address,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have short : is_aligned_vaddr (.Virtaddr (address a.b.entry 462)) 4 = false := by
    change (Int.tmod (Int.ofNat (address a.b.entry 462).toNat) 4 == 0) = false
    have rem : (Int.ofNat (address a.b.entry 462).toNat).tmod 4 = Int.ofNat ((address a.b.entry 462).toNat % 4) :=
      (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat (address a.b.entry 462).toNat) (b := 4)
        (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
    rw [rem, odd]
    rfl
  have len : fetchWidth (address a.b.entry 462) 462 = 2 := by
    rw [fetchWidth,short,show isRVC (halfword 462) = true by decide +kernel]
    rfl
  have span : (a.b.code .linuxRV).size = 464 := rfl
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 440).2;omega) (fw 440).1 (singleAccess (show reads .linuxRV a.b (spill .linuxRV a.b 0) 8 from
    .inr (.inr (.inr (Geometry.inStack (g.frameWord (off := 0) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 442).2;omega) (fw 442).1 (singleAccess (show reads .linuxRV a.b (spill .linuxRV a.b 8) 8 from
    .inr (.inr (.inr (Geometry.inStack (g.frameWord (off := 8) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 444).2;omega) (fw 444).1 (singleAccess (show reads .linuxRV a.b (spill .linuxRV a.b 16) 8 from
    .inr (.inr (.inr (Geometry.inStack (g.frameWord (off := 16) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 446).2;omega) (fw 446).1 (singleAccess (show reads .linuxRV a.b (spill .linuxRV a.b 24) 8 from
    .inr (.inr (.inr (Geometry.inStack (g.frameWord (off := 24) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 448).2;omega) (fw 448).1 (singleAccess (show reads .linuxRV a.b (spill .linuxRV a.b 32) 8 from
    .inr (.inr (.inr (Geometry.inStack (g.frameWord (off := 32) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 450).2;omega) (fw 450).1 (singleAccess (show reads .linuxRV a.b (spill .linuxRV a.b 40) 8 from
    .inr (.inr (.inr (Geometry.inStack (g.frameWord (off := 40) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 452).2;omega) (fw 452).1 (singleAccess (show reads .linuxRV a.b (spill .linuxRV a.b 48) 8 from
    .inr (.inr (.inr (Geometry.inStack (g.frameWord (off := 48) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 454).2;omega) (fw 454).1 (singleAccess (show reads .linuxRV a.b (spill .linuxRV a.b 56) 8 from
    .inr (.inr (.inr (Geometry.inStack (g.frameWord (off := 56) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 456).2;omega) (fw 456).1 (singleAccess (show reads .linuxRV a.b (spill .linuxRV a.b 64) 8 from
    .inr (.inr (.inr (Geometry.inStack (g.frameWord (off := 64) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 458).2;omega) (fw 458).1 (singleAccess (show reads .linuxRV a.b (spill .linuxRV a.b 72) 8 from
    .inr (.inr (.inr (Geometry.inStack (g.frameWord (off := 72) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 460).2;omega) (fw 460).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span,len];decide) (fw 462).1 noAccess) ?_
  exact Scoped.empty

theorem epilogue {m₀ : Bytes} (e : Loaded l a) (h : Ready l a m m₀ x s)
    (saved : Saved .linuxRV a.b m (spills a)) :
    ∃ t, Runs a (restoreLog a.b) s t ∧ restores a t ∧ t.regs.get? .x10 = some 0 ∧
      Recorded .linuxRV a.b m m₀ (bytes a t) x := by
  have g := e.geometry
  have p0 := h.pc
  have bank := saved.keep h.data.keeps
  have sp0 := h.sp
  have c0 := g.spillCell 0 (by decide) (by decide)
  have m0 : mappedBytes (mapping a s) (spill .linuxRV a.b 0) 8 = reg a.initial .x1 := by
    rw [mappedWord c0.fit (show bytes a s = bytes a s from bytes_mem_congr rfl)]
    exact bank.value 0 _ (by simp [spills])
  have init0 : a.initial.regs.get? .x1 = some (reg a.initial .x1) := by
    have live : (a.initial.regs.get? .x1).isSome := by rw [e.returning];rfl
    unfold reg
    cases eq : a.initial.regs.get? .x1 <;> simp [eq] at live ⊢
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 2) (dst := 1) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp0 0 rfl
    (spill .linuxRV a.b 0) rfl ⟨by decide,c0.aligned,.inr (.inr (.inr c0.read))⟩
    (.inr (by rw [m0];exact init0))
  rw [m0] at r0 p1
  let u1 := regStep l.actualEntry 440 s 1 (reg a.initial .x1)
  change At (a := a) l u1 442 at p1
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := sp0.regKeep (by decide)
  have c1 := g.spillCell 8 (by decide) (by decide)
  have m1 : mappedBytes (mapping a u1) (spill .linuxRV a.b 8) 8 = reg a.initial .x8 := by
    rw [mappedWord c1.fit (show bytes a u1 = bytes a s from bytes_mem_congr rfl)]
    exact bank.value 8 _ (by simp [spills])
  have init1 : a.initial.regs.get? .x8 = some (reg a.initial .x8) := by
    have live : (a.initial.regs.get? .x8).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x8 <;> simp [eq] at live ⊢
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 2) (dst := 8) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp1 8 rfl
    (spill .linuxRV a.b 8) rfl ⟨by decide,c1.aligned,.inr (.inr (.inr c1.read))⟩
    (.inr (by rw [m1];exact init1))
  rw [m1] at r1 p2
  let u2 := regStep l.actualEntry 442 u1 8 (reg a.initial .x8)
  change At (a := a) l u2 444 at p2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.regKeep (by decide)
  have c2 := g.spillCell 16 (by decide) (by decide)
  have m2 : mappedBytes (mapping a u2) (spill .linuxRV a.b 16) 8 = reg a.initial .x9 := by
    rw [mappedWord c2.fit (show bytes a u2 = bytes a s from bytes_mem_congr rfl)]
    exact bank.value 16 _ (by simp [spills])
  have init2 : a.initial.regs.get? .x9 = some (reg a.initial .x9) := by
    have live : (a.initial.regs.get? .x9).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x9 <;> simp [eq] at live ⊢
  obtain ⟨r2,p3⟩ := one_load8 e p2 (src := 2) (dst := 9) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp2 16 rfl
    (spill .linuxRV a.b 16) rfl ⟨by decide,c2.aligned,.inr (.inr (.inr c2.read))⟩
    (.inr (by rw [m2];exact init2))
  rw [m2] at r2 p3
  let u3 := regStep l.actualEntry 444 u2 9 (reg a.initial .x9)
  change At (a := a) l u3 446 at p3
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := sp2.regKeep (by decide)
  have c3 := g.spillCell 24 (by decide) (by decide)
  have m3 : mappedBytes (mapping a u3) (spill .linuxRV a.b 24) 8 = reg a.initial .x18 := by
    rw [mappedWord c3.fit (show bytes a u3 = bytes a s from bytes_mem_congr rfl)]
    exact bank.value 24 _ (by simp [spills])
  have init3 : a.initial.regs.get? .x18 = some (reg a.initial .x18) := by
    have live : (a.initial.regs.get? .x18).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x18 <;> simp [eq] at live ⊢
  obtain ⟨r3,p4⟩ := one_load8 e p3 (src := 2) (dst := 18) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp3 24 rfl
    (spill .linuxRV a.b 24) rfl ⟨by decide,c3.aligned,.inr (.inr (.inr c3.read))⟩
    (.inr (by rw [m3];exact init3))
  rw [m3] at r3 p4
  let u4 := regStep l.actualEntry 446 u3 18 (reg a.initial .x18)
  change At (a := a) l u4 448 at p4
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := sp3.regKeep (by decide)
  have c4 := g.spillCell 32 (by decide) (by decide)
  have m4 : mappedBytes (mapping a u4) (spill .linuxRV a.b 32) 8 = reg a.initial .x19 := by
    rw [mappedWord c4.fit (show bytes a u4 = bytes a s from bytes_mem_congr rfl)]
    exact bank.value 32 _ (by simp [spills])
  have init4 : a.initial.regs.get? .x19 = some (reg a.initial .x19) := by
    have live : (a.initial.regs.get? .x19).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x19 <;> simp [eq] at live ⊢
  obtain ⟨r4,p5⟩ := one_load8 e p4 (src := 2) (dst := 19) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp4 32 rfl
    (spill .linuxRV a.b 32) rfl ⟨by decide,c4.aligned,.inr (.inr (.inr c4.read))⟩
    (.inr (by rw [m4];exact init4))
  rw [m4] at r4 p5
  let u5 := regStep l.actualEntry 448 u4 19 (reg a.initial .x19)
  change At (a := a) l u5 450 at p5
  have sp5 : HasWord u5 2 (a.b.fp .linuxRV) := sp4.regKeep (by decide)
  have c5 := g.spillCell 40 (by decide) (by decide)
  have m5 : mappedBytes (mapping a u5) (spill .linuxRV a.b 40) 8 = reg a.initial .x20 := by
    rw [mappedWord c5.fit (show bytes a u5 = bytes a s from bytes_mem_congr rfl)]
    exact bank.value 40 _ (by simp [spills])
  have init5 : a.initial.regs.get? .x20 = some (reg a.initial .x20) := by
    have live : (a.initial.regs.get? .x20).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x20 <;> simp [eq] at live ⊢
  obtain ⟨r5,p6⟩ := one_load8 e p5 (src := 2) (dst := 20) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp5 40 rfl
    (spill .linuxRV a.b 40) rfl ⟨by decide,c5.aligned,.inr (.inr (.inr c5.read))⟩
    (.inr (by rw [m5];exact init5))
  rw [m5] at r5 p6
  let u6 := regStep l.actualEntry 450 u5 20 (reg a.initial .x20)
  change At (a := a) l u6 452 at p6
  have sp6 : HasWord u6 2 (a.b.fp .linuxRV) := sp5.regKeep (by decide)
  have c6 := g.spillCell 48 (by decide) (by decide)
  have m6 : mappedBytes (mapping a u6) (spill .linuxRV a.b 48) 8 = reg a.initial .x21 := by
    rw [mappedWord c6.fit (show bytes a u6 = bytes a s from bytes_mem_congr rfl)]
    exact bank.value 48 _ (by simp [spills])
  have init6 : a.initial.regs.get? .x21 = some (reg a.initial .x21) := by
    have live : (a.initial.regs.get? .x21).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x21 <;> simp [eq] at live ⊢
  obtain ⟨r6,p7⟩ := one_load8 e p6 (src := 2) (dst := 21) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp6 48 rfl
    (spill .linuxRV a.b 48) rfl ⟨by decide,c6.aligned,.inr (.inr (.inr c6.read))⟩
    (.inr (by rw [m6];exact init6))
  rw [m6] at r6 p7
  let u7 := regStep l.actualEntry 452 u6 21 (reg a.initial .x21)
  change At (a := a) l u7 454 at p7
  have sp7 : HasWord u7 2 (a.b.fp .linuxRV) := sp6.regKeep (by decide)
  have c7 := g.spillCell 56 (by decide) (by decide)
  have m7 : mappedBytes (mapping a u7) (spill .linuxRV a.b 56) 8 = reg a.initial .x22 := by
    rw [mappedWord c7.fit (show bytes a u7 = bytes a s from bytes_mem_congr rfl)]
    exact bank.value 56 _ (by simp [spills])
  have init7 : a.initial.regs.get? .x22 = some (reg a.initial .x22) := by
    have live : (a.initial.regs.get? .x22).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x22 <;> simp [eq] at live ⊢
  obtain ⟨r7,p8⟩ := one_load8 e p7 (src := 2) (dst := 22) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp7 56 rfl
    (spill .linuxRV a.b 56) rfl ⟨by decide,c7.aligned,.inr (.inr (.inr c7.read))⟩
    (.inr (by rw [m7];exact init7))
  rw [m7] at r7 p8
  let u8 := regStep l.actualEntry 454 u7 22 (reg a.initial .x22)
  change At (a := a) l u8 456 at p8
  have sp8 : HasWord u8 2 (a.b.fp .linuxRV) := sp7.regKeep (by decide)
  have c8 := g.spillCell 64 (by decide) (by decide)
  have m8 : mappedBytes (mapping a u8) (spill .linuxRV a.b 64) 8 = reg a.initial .x23 := by
    rw [mappedWord c8.fit (show bytes a u8 = bytes a s from bytes_mem_congr rfl)]
    exact bank.value 64 _ (by simp [spills])
  have init8 : a.initial.regs.get? .x23 = some (reg a.initial .x23) := by
    have live : (a.initial.regs.get? .x23).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x23 <;> simp [eq] at live ⊢
  obtain ⟨r8,p9⟩ := one_load8 e p8 (src := 2) (dst := 23) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp8 64 rfl
    (spill .linuxRV a.b 64) rfl ⟨by decide,c8.aligned,.inr (.inr (.inr c8.read))⟩
    (.inr (by rw [m8];exact init8))
  rw [m8] at r8 p9
  let u9 := regStep l.actualEntry 456 u8 23 (reg a.initial .x23)
  change At (a := a) l u9 458 at p9
  have sp9 : HasWord u9 2 (a.b.fp .linuxRV) := sp8.regKeep (by decide)
  have c9 := g.spillCell 72 (by decide) (by decide)
  have m9 : mappedBytes (mapping a u9) (spill .linuxRV a.b 72) 8 = reg a.initial .x24 := by
    rw [mappedWord c9.fit (show bytes a u9 = bytes a s from bytes_mem_congr rfl)]
    exact bank.value 72 _ (by simp [spills])
  have init9 : a.initial.regs.get? .x24 = some (reg a.initial .x24) := by
    have live : (a.initial.regs.get? .x24).isSome := e.registers _ (by simp)
    unfold reg
    cases eq : a.initial.regs.get? .x24 <;> simp [eq] at live ⊢
  obtain ⟨r9,p10⟩ := one_load8 e p9 (src := 2) (dst := 24) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp9 72 rfl
    (spill .linuxRV a.b 72) rfl ⟨by decide,c9.aligned,.inr (.inr (.inr c9.read))⟩
    (.inr (by rw [m9];exact init9))
  rw [m9] at r9 p10
  let u10 := regStep l.actualEntry 458 u9 24 (reg a.initial .x24)
  change At (a := a) l u10 460 at p10
  have sp10 : HasWord u10 2 (a.b.fp .linuxRV) := sp9.regKeep (by decide)
  obtain ⟨r10,p11⟩ := one_addi e p10 (src := 2) (dst := 2) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall])
    _ sp10 176 rfl
  have back : a.b.fp .linuxRV + sign_extend (m := 64) (176 : BitVec 12) = a.b.sp := by
    change a.b.sp - 176 + 176 = _
    bv_omega
  rw [back] at r10 p11
  let u11 := regStep l.actualEntry 460 u10 2 a.b.sp
  change At (a := a) l u11 462 at p11
  have ret : HasWord u11 1 (reg a.initial .x1) := by
    iterate 10 apply HasWord.regKeep _ (by decide)
    exact word_set (validReg _ (by decide)) _
  have link : u11.regs.get? .x1 = some (continuation l) := by
    rw [← e.located.returning,← e.returning,init0]
    exact ret
  obtain ⟨r11,pc,f⟩ := one_return e p11 (by decide +kernel) link rfl
  let u12 := jumpStep l.actualEntry 462 u11 (continuation l)
  have run := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11)))))))))))
  have steps : Runs a (restoreLog a.b) s u12 := by
    rw [restoreLog,e.located.entry,show spill .linuxRV a.b 0 = a.b.fp .linuxRV by simp [spill]]
    simp only [observe,reg2 sp0,reg2 sp1,reg2 sp2,reg2 sp3,reg2 sp4,reg2 sp5,reg2 sp6,reg2 sp7,reg2 sp8,reg2 sp9] at run
    exact run
  have status : HasWord u12 10 0 := by
    apply HasWord.jump
    iterate 11 apply HasWord.regKeep _ (by decide)
    exact h.status
  have keep : ∀ r, ¬ volatileReg r → a.initial.regs.get? r = u12.regs.get? r := by
    intro r nr
    by_cases allow : duringCall r
    · rcases allow with bad|known
      · exact (nr bad).elim
      simp only [List.mem_cons,List.not_mem_nil,or_false] at known
      rcases known with rfl|rfl|rfl|rfl|rfl
      · rw [init0]
        exact (show HasWord u12 1 (reg a.initial .x1) from ret.jump).symm
      · rw [e.stack]
        have prior : HasWord u11 2 a.b.sp := word_set (validReg _ (by decide)) _
        exact (show HasWord u12 2 a.b.sp from prior.jump).symm
      · rw [init1]
        symm
        change HasWord u12 8 (reg a.initial .x8)
        apply HasWord.jump
        iterate 9 apply HasWord.regKeep _ (by decide)
        exact word_set (validReg _ (by decide)) _
      · rw [init2]
        symm
        change HasWord u12 9 (reg a.initial .x9)
        apply HasWord.jump
        iterate 8 apply HasWord.regKeep _ (by decide)
        exact word_set (validReg _ (by decide)) _
      · rw [init3]
        symm
        change HasWord u12 18 (reg a.initial .x18)
        apply HasWord.jump
        iterate 7 apply HasWord.regKeep _ (by decide)
        exact word_set (validReg _ (by decide)) _
    exact f.regs _ allow
  have mem : bytes a u12 = bytes a s := bytes_mem_congr rfl
  exact ⟨u12,steps,⟨pc.trans (congrArg some e.located.returning.symm),keep,f.ram,f.retains⟩,
    status,by rw [mem];exact h.data⟩

end Quic.TPWrite.RISCV64
