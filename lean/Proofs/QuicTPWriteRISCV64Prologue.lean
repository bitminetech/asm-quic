import Proofs.QuicTPWriteSpills
import Proofs.QuicTPWriteRISCV64Body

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

def spills (a : Invocation) : List (Nat × Address) :=
  [(72,reg a.initial .x24),
   (64,reg a.initial .x23),
   (56,reg a.initial .x22),
   (48,reg a.initial .x21),
   (40,reg a.initial .x20),
   (32,reg a.initial .x19),
   (24,reg a.initial .x18),
   (16,reg a.initial .x9),
   (8,reg a.initial .x8),
   (0,reg a.initial .x1)]

def saveLog (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 0,fetchWidth (address b.entry 0) 0,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 2,fetchWidth (address b.entry 2) 2,[(.write,spill .linuxRV b 0,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 4,fetchWidth (address b.entry 4) 4,[(.write,spill .linuxRV b 8,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 6,fetchWidth (address b.entry 6) 6,[(.write,spill .linuxRV b 16,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 8,fetchWidth (address b.entry 8) 8,[(.write,spill .linuxRV b 24,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 10,fetchWidth (address b.entry 10) 10,[(.write,spill .linuxRV b 32,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 12,fetchWidth (address b.entry 12) 12,[(.write,spill .linuxRV b 40,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 14,fetchWidth (address b.entry 14) 14,[(.write,spill .linuxRV b 48,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 16,fetchWidth (address b.entry 16) 16,[(.write,spill .linuxRV b 56,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 18,fetchWidth (address b.entry 18) 18,[(.write,spill .linuxRV b 64,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 20,fetchWidth (address b.entry 20) 20,[(.write,spill .linuxRV b 72,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 22,fetchWidth (address b.entry 22) 22,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 24,fetchWidth (address b.entry 24) 24,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 26,fetchWidth (address b.entry 26) 26,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 28,fetchWidth (address b.entry 28) 28,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 32,fetchWidth (address b.entry 32) 32,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 34,fetchWidth (address b.entry 34) 34,[(.write,field .linuxRV b 16,8)]⟩]

theorem saveScope (e : Loaded l a) : Scoped .linuxRV a.b (saveLog a.b) := by
  have g := e.geometry
  unfold saveLog
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  have span : (a.b.code .linuxRV).size = 464 := rfl
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 0).2;omega) (fw 0).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 2).2;omega) (fw 2).1 (singleAccess (show writes .linuxRV a.b (spill .linuxRV a.b 0) 8 from
    .inr (.inr (g.frameWord (off := 0) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 4).2;omega) (fw 4).1 (singleAccess (show writes .linuxRV a.b (spill .linuxRV a.b 8) 8 from
    .inr (.inr (g.frameWord (off := 8) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 6).2;omega) (fw 6).1 (singleAccess (show writes .linuxRV a.b (spill .linuxRV a.b 16) 8 from
    .inr (.inr (g.frameWord (off := 16) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 8).2;omega) (fw 8).1 (singleAccess (show writes .linuxRV a.b (spill .linuxRV a.b 24) 8 from
    .inr (.inr (g.frameWord (off := 24) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 10).2;omega) (fw 10).1 (singleAccess (show writes .linuxRV a.b (spill .linuxRV a.b 32) 8 from
    .inr (.inr (g.frameWord (off := 32) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 12).2;omega) (fw 12).1 (singleAccess (show writes .linuxRV a.b (spill .linuxRV a.b 40) 8 from
    .inr (.inr (g.frameWord (off := 40) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 14).2;omega) (fw 14).1 (singleAccess (show writes .linuxRV a.b (spill .linuxRV a.b 48) 8 from
    .inr (.inr (g.frameWord (off := 48) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 16).2;omega) (fw 16).1 (singleAccess (show writes .linuxRV a.b (spill .linuxRV a.b 56) 8 from
    .inr (.inr (g.frameWord (off := 56) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 18).2;omega) (fw 18).1 (singleAccess (show writes .linuxRV a.b (spill .linuxRV a.b 64) 8 from
    .inr (.inr (g.frameWord (off := 64) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 20).2;omega) (fw 20).1 (singleAccess (show writes .linuxRV a.b (spill .linuxRV a.b 72) 8 from
    .inr (.inr (g.frameWord (off := 72) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 22).2;omega) (fw 22).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 24).2;omega) (fw 24).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 26).2;omega) (fw 26).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 28).2;omega) (fw 28).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 32).2;omega) (fw 32).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 34).2;omega) (fw 34).1 (singleAccess (show writes .linuxRV a.b (field .linuxRV a.b 16) 8 from
    .inr (.inr (g.slot (by decide) (by decide)).write)))) ?_
  exact Scoped.empty

theorem prologue (e : Loaded l a) :
    ∃ t, Runs a (saveLog a.b) a.initial t ∧
      Started .linuxRV a.b (bytes a a.initial) (bytes a t) (spills a) ∧
      Cursor l a (bytes a t) [] 36 t := by
  have g := e.geometry
  have cap := g.slot (i := 16) (by decide) (by decide)
  have b0 := Saving.start .linuxRV a.b (bytes a a.initial)

  have p0 : At (a := a) l a.initial 0 := by
    refine ⟨?_,CallFrame.start _⟩
    rw [e.pc,← e.located.entry];simp [address]
  have sp0 : HasWord a.initial 2 a.b.sp := e.stack
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 2) (dst := 2) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall])
    _ sp0 (-176) rfl
  have sub : a.b.sp + sign_extend (m := 64) (-176 : BitVec 12) = a.b.fp .linuxRV := by
    rw [Buffers.fp,BitVec.sub_eq_add_neg];rfl
  rw [sub] at r0 p1
  let u1 := regStep l.actualEntry 0 a.initial 2 (a.b.fp .linuxRV)
  change At (a := a) l u1 2 at p1
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := word_set (validReg _ (by decide)) _
  have init1 : HasWord a.initial 1 (reg a.initial .x1) := by
    change a.initial.regs.get? .x1 = some (reg a.initial .x1)
    have live : (a.initial.regs.get? .x1).isSome := by rw [e.returning];rfl
    unfold reg
    cases h : a.initial.regs.get? .x1 <;> simp [h] at live ⊢
  have v1 : HasWord u1 1 (reg a.initial .x1) :=
    by
      repeat' apply HasWord.storeKeep
      exact init1.regKeep (by decide)
  have c1 := g.spillCell 0 (by decide) (by decide)
  let u2 := storeStep l.actualEntry 2 u1 (a.physical (spill .linuxRV a.b 0)) 8
    ((reg a.initial .x1 : Address).setWidth (8*8))
  obtain ⟨r1,p2⟩ := one_store8 e p1 (base := 2) (src := 1) (by decide +kernel)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (spill .linuxRV a.b 0)
    sp1 v1 0 rfl rfl ⟨by decide,c1.aligned,.inr (.inr c1.write)⟩ c1.aligned
  change At (a := a) l u2 4 at p2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.storeKeep
  have m1 : bytes a u2 = written (bytes a u1) (spill .linuxRV a.b 0) (reg a.initial .x1) :=
    slot_store (off := 2) (w := reg a.initial .x1) (s := u1) e c1
  have b1 := b0.save g (i := 0) (by decide) (by decide) (by decide) (by simp) m1
  have init2 : HasWord a.initial 8 (reg a.initial .x8) := by
    change a.initial.regs.get? .x8 = some (reg a.initial .x8)
    have live : (a.initial.regs.get? .x8).isSome := e.registers _ (by simp)
    unfold reg
    cases h : a.initial.regs.get? .x8 <;> simp [h] at live ⊢
  have v2 : HasWord u2 8 (reg a.initial .x8) :=
    by
      repeat' apply HasWord.storeKeep
      exact init2.regKeep (by decide)
  have c2 := g.spillCell 8 (by decide) (by decide)
  let u3 := storeStep l.actualEntry 4 u2 (a.physical (spill .linuxRV a.b 8)) 8
    ((reg a.initial .x8 : Address).setWidth (8*8))
  obtain ⟨r2,p3⟩ := one_store8 e p2 (base := 2) (src := 8) (by decide +kernel)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (spill .linuxRV a.b 8)
    sp2 v2 8 rfl rfl ⟨by decide,c2.aligned,.inr (.inr c2.write)⟩ c2.aligned
  change At (a := a) l u3 6 at p3
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := sp2.storeKeep
  have m2 : bytes a u3 = written (bytes a u2) (spill .linuxRV a.b 8) (reg a.initial .x8) :=
    slot_store (off := 4) (w := reg a.initial .x8) (s := u2) e c2
  have b2 := b1.save g (i := 8) (by decide) (by decide) (by decide) (by simp) m2
  have init3 : HasWord a.initial 9 (reg a.initial .x9) := by
    change a.initial.regs.get? .x9 = some (reg a.initial .x9)
    have live : (a.initial.regs.get? .x9).isSome := e.registers _ (by simp)
    unfold reg
    cases h : a.initial.regs.get? .x9 <;> simp [h] at live ⊢
  have v3 : HasWord u3 9 (reg a.initial .x9) :=
    by
      repeat' apply HasWord.storeKeep
      exact init3.regKeep (by decide)
  have c3 := g.spillCell 16 (by decide) (by decide)
  let u4 := storeStep l.actualEntry 6 u3 (a.physical (spill .linuxRV a.b 16)) 8
    ((reg a.initial .x9 : Address).setWidth (8*8))
  obtain ⟨r3,p4⟩ := one_store8 e p3 (base := 2) (src := 9) (by decide +kernel)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (spill .linuxRV a.b 16)
    sp3 v3 16 rfl rfl ⟨by decide,c3.aligned,.inr (.inr c3.write)⟩ c3.aligned
  change At (a := a) l u4 8 at p4
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := sp3.storeKeep
  have m3 : bytes a u4 = written (bytes a u3) (spill .linuxRV a.b 16) (reg a.initial .x9) :=
    slot_store (off := 6) (w := reg a.initial .x9) (s := u3) e c3
  have b3 := b2.save g (i := 16) (by decide) (by decide) (by decide) (by simp) m3
  have init4 : HasWord a.initial 18 (reg a.initial .x18) := by
    change a.initial.regs.get? .x18 = some (reg a.initial .x18)
    have live : (a.initial.regs.get? .x18).isSome := e.registers _ (by simp)
    unfold reg
    cases h : a.initial.regs.get? .x18 <;> simp [h] at live ⊢
  have v4 : HasWord u4 18 (reg a.initial .x18) :=
    by
      repeat' apply HasWord.storeKeep
      exact init4.regKeep (by decide)
  have c4 := g.spillCell 24 (by decide) (by decide)
  let u5 := storeStep l.actualEntry 8 u4 (a.physical (spill .linuxRV a.b 24)) 8
    ((reg a.initial .x18 : Address).setWidth (8*8))
  obtain ⟨r4,p5⟩ := one_store8 e p4 (base := 2) (src := 18) (by decide +kernel)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (spill .linuxRV a.b 24)
    sp4 v4 24 rfl rfl ⟨by decide,c4.aligned,.inr (.inr c4.write)⟩ c4.aligned
  change At (a := a) l u5 10 at p5
  have sp5 : HasWord u5 2 (a.b.fp .linuxRV) := sp4.storeKeep
  have m4 : bytes a u5 = written (bytes a u4) (spill .linuxRV a.b 24) (reg a.initial .x18) :=
    slot_store (off := 8) (w := reg a.initial .x18) (s := u4) e c4
  have b4 := b3.save g (i := 24) (by decide) (by decide) (by decide) (by simp) m4
  have init5 : HasWord a.initial 19 (reg a.initial .x19) := by
    change a.initial.regs.get? .x19 = some (reg a.initial .x19)
    have live : (a.initial.regs.get? .x19).isSome := e.registers _ (by simp)
    unfold reg
    cases h : a.initial.regs.get? .x19 <;> simp [h] at live ⊢
  have v5 : HasWord u5 19 (reg a.initial .x19) :=
    by
      repeat' apply HasWord.storeKeep
      exact init5.regKeep (by decide)
  have c5 := g.spillCell 32 (by decide) (by decide)
  let u6 := storeStep l.actualEntry 10 u5 (a.physical (spill .linuxRV a.b 32)) 8
    ((reg a.initial .x19 : Address).setWidth (8*8))
  obtain ⟨r5,p6⟩ := one_store8 e p5 (base := 2) (src := 19) (by decide +kernel)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (spill .linuxRV a.b 32)
    sp5 v5 32 rfl rfl ⟨by decide,c5.aligned,.inr (.inr c5.write)⟩ c5.aligned
  change At (a := a) l u6 12 at p6
  have sp6 : HasWord u6 2 (a.b.fp .linuxRV) := sp5.storeKeep
  have m5 : bytes a u6 = written (bytes a u5) (spill .linuxRV a.b 32) (reg a.initial .x19) :=
    slot_store (off := 10) (w := reg a.initial .x19) (s := u5) e c5
  have b5 := b4.save g (i := 32) (by decide) (by decide) (by decide) (by simp) m5
  have init6 : HasWord a.initial 20 (reg a.initial .x20) := by
    change a.initial.regs.get? .x20 = some (reg a.initial .x20)
    have live : (a.initial.regs.get? .x20).isSome := e.registers _ (by simp)
    unfold reg
    cases h : a.initial.regs.get? .x20 <;> simp [h] at live ⊢
  have v6 : HasWord u6 20 (reg a.initial .x20) :=
    by
      repeat' apply HasWord.storeKeep
      exact init6.regKeep (by decide)
  have c6 := g.spillCell 40 (by decide) (by decide)
  let u7 := storeStep l.actualEntry 12 u6 (a.physical (spill .linuxRV a.b 40)) 8
    ((reg a.initial .x20 : Address).setWidth (8*8))
  obtain ⟨r6,p7⟩ := one_store8 e p6 (base := 2) (src := 20) (by decide +kernel)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (spill .linuxRV a.b 40)
    sp6 v6 40 rfl rfl ⟨by decide,c6.aligned,.inr (.inr c6.write)⟩ c6.aligned
  change At (a := a) l u7 14 at p7
  have sp7 : HasWord u7 2 (a.b.fp .linuxRV) := sp6.storeKeep
  have m6 : bytes a u7 = written (bytes a u6) (spill .linuxRV a.b 40) (reg a.initial .x20) :=
    slot_store (off := 12) (w := reg a.initial .x20) (s := u6) e c6
  have b6 := b5.save g (i := 40) (by decide) (by decide) (by decide) (by simp) m6
  have init7 : HasWord a.initial 21 (reg a.initial .x21) := by
    change a.initial.regs.get? .x21 = some (reg a.initial .x21)
    have live : (a.initial.regs.get? .x21).isSome := e.registers _ (by simp)
    unfold reg
    cases h : a.initial.regs.get? .x21 <;> simp [h] at live ⊢
  have v7 : HasWord u7 21 (reg a.initial .x21) :=
    by
      repeat' apply HasWord.storeKeep
      exact init7.regKeep (by decide)
  have c7 := g.spillCell 48 (by decide) (by decide)
  let u8 := storeStep l.actualEntry 14 u7 (a.physical (spill .linuxRV a.b 48)) 8
    ((reg a.initial .x21 : Address).setWidth (8*8))
  obtain ⟨r7,p8⟩ := one_store8 e p7 (base := 2) (src := 21) (by decide +kernel)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (spill .linuxRV a.b 48)
    sp7 v7 48 rfl rfl ⟨by decide,c7.aligned,.inr (.inr c7.write)⟩ c7.aligned
  change At (a := a) l u8 16 at p8
  have sp8 : HasWord u8 2 (a.b.fp .linuxRV) := sp7.storeKeep
  have m7 : bytes a u8 = written (bytes a u7) (spill .linuxRV a.b 48) (reg a.initial .x21) :=
    slot_store (off := 14) (w := reg a.initial .x21) (s := u7) e c7
  have b7 := b6.save g (i := 48) (by decide) (by decide) (by decide) (by simp) m7
  have init8 : HasWord a.initial 22 (reg a.initial .x22) := by
    change a.initial.regs.get? .x22 = some (reg a.initial .x22)
    have live : (a.initial.regs.get? .x22).isSome := e.registers _ (by simp)
    unfold reg
    cases h : a.initial.regs.get? .x22 <;> simp [h] at live ⊢
  have v8 : HasWord u8 22 (reg a.initial .x22) :=
    by
      repeat' apply HasWord.storeKeep
      exact init8.regKeep (by decide)
  have c8 := g.spillCell 56 (by decide) (by decide)
  let u9 := storeStep l.actualEntry 16 u8 (a.physical (spill .linuxRV a.b 56)) 8
    ((reg a.initial .x22 : Address).setWidth (8*8))
  obtain ⟨r8,p9⟩ := one_store8 e p8 (base := 2) (src := 22) (by decide +kernel)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (spill .linuxRV a.b 56)
    sp8 v8 56 rfl rfl ⟨by decide,c8.aligned,.inr (.inr c8.write)⟩ c8.aligned
  change At (a := a) l u9 18 at p9
  have sp9 : HasWord u9 2 (a.b.fp .linuxRV) := sp8.storeKeep
  have m8 : bytes a u9 = written (bytes a u8) (spill .linuxRV a.b 56) (reg a.initial .x22) :=
    slot_store (off := 16) (w := reg a.initial .x22) (s := u8) e c8
  have b8 := b7.save g (i := 56) (by decide) (by decide) (by decide) (by simp) m8
  have init9 : HasWord a.initial 23 (reg a.initial .x23) := by
    change a.initial.regs.get? .x23 = some (reg a.initial .x23)
    have live : (a.initial.regs.get? .x23).isSome := e.registers _ (by simp)
    unfold reg
    cases h : a.initial.regs.get? .x23 <;> simp [h] at live ⊢
  have v9 : HasWord u9 23 (reg a.initial .x23) :=
    by
      repeat' apply HasWord.storeKeep
      exact init9.regKeep (by decide)
  have c9 := g.spillCell 64 (by decide) (by decide)
  let u10 := storeStep l.actualEntry 18 u9 (a.physical (spill .linuxRV a.b 64)) 8
    ((reg a.initial .x23 : Address).setWidth (8*8))
  obtain ⟨r9,p10⟩ := one_store8 e p9 (base := 2) (src := 23) (by decide +kernel)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (spill .linuxRV a.b 64)
    sp9 v9 64 rfl rfl ⟨by decide,c9.aligned,.inr (.inr c9.write)⟩ c9.aligned
  change At (a := a) l u10 20 at p10
  have sp10 : HasWord u10 2 (a.b.fp .linuxRV) := sp9.storeKeep
  have m9 : bytes a u10 = written (bytes a u9) (spill .linuxRV a.b 64) (reg a.initial .x23) :=
    slot_store (off := 18) (w := reg a.initial .x23) (s := u9) e c9
  have b9 := b8.save g (i := 64) (by decide) (by decide) (by decide) (by simp) m9
  have init10 : HasWord a.initial 24 (reg a.initial .x24) := by
    change a.initial.regs.get? .x24 = some (reg a.initial .x24)
    have live : (a.initial.regs.get? .x24).isSome := e.registers _ (by simp)
    unfold reg
    cases h : a.initial.regs.get? .x24 <;> simp [h] at live ⊢
  have v10 : HasWord u10 24 (reg a.initial .x24) :=
    by
      repeat' apply HasWord.storeKeep
      exact init10.regKeep (by decide)
  have c10 := g.spillCell 72 (by decide) (by decide)
  let u11 := storeStep l.actualEntry 20 u10 (a.physical (spill .linuxRV a.b 72)) 8
    ((reg a.initial .x24 : Address).setWidth (8*8))
  obtain ⟨r10,p11⟩ := one_store8 e p10 (base := 2) (src := 24) (by decide +kernel)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (spill .linuxRV a.b 72)
    sp10 v10 72 rfl rfl ⟨by decide,c10.aligned,.inr (.inr c10.write)⟩ c10.aligned
  change At (a := a) l u11 22 at p11
  have sp11 : HasWord u11 2 (a.b.fp .linuxRV) := sp10.storeKeep
  have m10 : bytes a u11 = written (bytes a u10) (spill .linuxRV a.b 72) (reg a.initial .x24) :=
    slot_store (off := 20) (w := reg a.initial .x24) (s := u10) e c10
  have b10 := b9.save g (i := 72) (by decide) (by decide) (by decide) (by simp) m10
  have arg11 : HasWord a.initial 10 a.b.config := e.config
  have src11 : HasWord u11 10 a.b.config := by
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    exact arg11.regKeep (by decide)
  obtain ⟨r11,p12⟩ := one_add e p11 (lhs := 0) (rhs := 10) (dst := 8) (by decide +kernel)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) 0 _ rfl src11 rfl
  have zero11 : (0 : Address) + a.b.config = a.b.config := by simp
  rw [zero11] at r11 p12
  let u12 := regStep l.actualEntry 22 u11 8 a.b.config
  change At (a := a) l u12 24 at p12
  have v12 : HasWord u12 8 a.b.config := word_set (validReg _ (by decide)) _
  have sp12 : HasWord u12 2 (a.b.fp .linuxRV) := sp11.regKeep (by decide)
  have arg12 : HasWord a.initial 11 a.b.connection := e.connection
  have src12 : HasWord u12 11 a.b.connection := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    exact arg12.regKeep (by decide)
  obtain ⟨r12,p13⟩ := one_add e p12 (lhs := 0) (rhs := 11) (dst := 9) (by decide +kernel)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) 0 _ rfl src12 rfl
  have zero12 : (0 : Address) + a.b.connection = a.b.connection := by simp
  rw [zero12] at r12 p13
  let u13 := regStep l.actualEntry 24 u12 9 a.b.connection
  change At (a := a) l u13 26 at p13
  have v13 : HasWord u13 9 a.b.connection := word_set (validReg _ (by decide)) _
  have sp13 : HasWord u13 2 (a.b.fp .linuxRV) := sp12.regKeep (by decide)
  have arg13 : HasWord a.initial 12 a.b.answer := e.answer
  have src13 : HasWord u13 12 a.b.answer := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    exact arg13.regKeep (by decide)
  obtain ⟨r13,p14⟩ := one_add e p13 (lhs := 0) (rhs := 12) (dst := 18) (by decide +kernel)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) 0 _ rfl src13 rfl
  have zero13 : (0 : Address) + a.b.answer = a.b.answer := by simp
  rw [zero13] at r13 p14
  let u14 := regStep l.actualEntry 26 u13 18 a.b.answer
  change At (a := a) l u14 28 at p14
  have v14 : HasWord u14 18 a.b.answer := word_set (validReg _ (by decide)) _
  have sp14 : HasWord u14 2 (a.b.fp .linuxRV) := sp13.regKeep (by decide)
  obtain ⟨r14,p15⟩ := one_addi e p14 (src := 12) (dst := 10) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (src13.regKeep (by decide)) 8 rfl
  let u15 := regStep l.actualEntry 28 u14 10 (a.b.answer+8)
  change At (a := a) l u15 32 at p15
  have v15 : HasWord u15 10 (a.b.answer+8) := word_set (validReg _ (by decide)) _
  have sp15 : HasWord u15 2 (a.b.fp .linuxRV) := sp14.regKeep (by decide)
  obtain ⟨r15,p16⟩ := one_addi e p15 (src := 0) (dst := 5) (by decide +kernel)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl 17 rfl
  let u16 := regStep l.actualEntry 32 u15 5 17
  change At (a := a) l u16 34 at p16
  have v16 : HasWord u16 5 17 := word_set (validReg _ (by decide)) _
  have sp16 : HasWord u16 2 (a.b.fp .linuxRV) := sp15.regKeep (by decide)
  have adr : a.b.fp .linuxRV + 128 = field .linuxRV a.b 16 := by
    change _ = a.b.fp .linuxRV + 112 + 16
    rw [BitVec.add_assoc];rfl
  obtain ⟨r16,p17⟩ := one_store8 e p16 (base := 2) (src := 5) (by decide +kernel)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (field .linuxRV a.b 16)
    sp16 v16 128 rfl adr ⟨by decide,cap.aligned,.inr (.inr cap.write)⟩ cap.aligned
  let u17 := storeStep l.actualEntry 34 u16 (a.physical (field .linuxRV a.b 16)) 8 17
  change At (a := a) l u17 36 at p17
  have store : bytes a u17 = written (bytes a u11) (field .linuxRV a.b 16) 17 :=
    slot_store (off := 34) (w := 17) (s := u16) e cap
  have saved := b10.init g store
  have run := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12.append (r13.append (r14.append (r15.append (r16))))))))))))))))
  have steps : Runs a (saveLog a.b) a.initial u17 := by
    rw [saveLog,e.located.entry,← adr]
    rw [show spill .linuxRV a.b 0 = a.b.fp .linuxRV by simp [spill]]
    simp only [observe,reg2 sp1,reg2 sp2,reg2 sp3,reg2 sp4,reg2 sp5,reg2 sp6,reg2 sp7,reg2 sp8,reg2 sp9,reg2 sp10,reg2 sp16] at run
    exact run
  refine ⟨u17,steps,saved,p17,saved.data,⟨?_,?_,?_⟩,?_,sp16.storeKeep⟩
  · apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact v12
  · apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact v13
  · apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact v14
  · simp only [dest,List.length_nil,BitVec.ofNat_eq_ofNat,BitVec.add_zero]
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    exact v15

end Quic.TPWrite.RISCV64
