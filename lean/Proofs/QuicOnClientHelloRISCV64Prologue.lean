import Proofs.QuicOnClientHelloRISCV64Init
import Proofs.QuicOnClientHelloRISCV64Step
import Proofs.QuicOnClientHelloInstalled

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

theorem validReg (n : Nat) (h : n ∈ [1,2,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]) :
    ValidReg n := by simpa [ValidReg] using h

theorem HasWord.regKeep {s : RAMMachine} {k dst off : Nat} {v w base : Address}
    (h : HasWord s k w) (diff : xreg k ≠ xreg dst) :
    HasWord (regStep base off s dst v) k w :=
  regStep_keeps h diff (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)

theorem HasWord.storeKeep {s : RAMMachine} {k off n : Nat} {w base p : Address} {data : BitVec (8*n)}
    (h : HasWord s k w) : HasWord (storeStep base off s p n data) k w :=
  store_keeps h (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)


theorem reg2 {v : Address} (h : HasWord s 2 v) : reg s .x2 = v := by
  change s.regs.get? .x2 = some v at h
  simp [reg,h]

theorem wordSlot (g : Geometry .linuxRV a.b) {d : Nat} (fit : d+8 ≤ 176) (al : d%8 = 0) :
    let x := cell .linuxRV a.b d
    canWrite a.b x 8 ∧ x.toNat+8 ≤ 2^64 := by
  have ok : inside (a.b.scratch .linuxRV) (cell .linuxRV a.b d) 8 :=
    g.frameWord fit (by decide)
  have pos : (cell .linuxRV a.b d).toNat = (a.b.fp .linuxRV).toNat + d :=
    offset_nat g.frameValid fit (by decide)
  have := g.fp_aligned
  exact ⟨⟨by decide,by omega,.inr (.inl ok)⟩,subvalid g.scratch ok⟩

theorem slot_store (e : Loaded l a) {x w : Address} {off : Nat}
    (h : canWrite a.b x 8 ∧ x.toNat+8 ≤ 2^64) :
    bytes a (storeStep l.actualEntry off s (a.physical x) 8 (w.setWidth (8*8))) =
      written (bytes a s) x w := by
  change bytes a (patch (stage l.actualEntry off s) (a.physical x) 8 (w.setWidth 64)) = _
  rw [BitVec.setWidth_eq]
  exact store_bytes (s := stage l.actualEntry off s) e h.2 h.1 w

def saved (s : RAMMachine) : List (Nat × Address) :=
  [(96,reg s .x27),
   (88,reg s .x26),
   (80,reg s .x25),
   (72,reg s .x24),
   (64,reg s .x23),
   (56,reg s .x22),
   (48,reg s .x21),
   (40,reg s .x20),
   (32,reg s .x19),
   (24,reg s .x18),
   (16,reg s .x9),
   (8,reg s .x8),
   (0,reg s .x1)]

def initLog (b : Buffers) : List Event :=
  [⟨address b.entry 2,fetchWidth (address b.entry 2) 2,[(.write,cell .linuxRV b 0,8)]⟩,
   ⟨address b.entry 4,fetchWidth (address b.entry 4) 4,[(.write,cell .linuxRV b 8,8)]⟩,
   ⟨address b.entry 6,fetchWidth (address b.entry 6) 6,[(.write,cell .linuxRV b 16,8)]⟩,
   ⟨address b.entry 8,fetchWidth (address b.entry 8) 8,[(.write,cell .linuxRV b 24,8)]⟩,
   ⟨address b.entry 10,fetchWidth (address b.entry 10) 10,[(.write,cell .linuxRV b 32,8)]⟩,
   ⟨address b.entry 12,fetchWidth (address b.entry 12) 12,[(.write,cell .linuxRV b 40,8)]⟩,
   ⟨address b.entry 14,fetchWidth (address b.entry 14) 14,[(.write,cell .linuxRV b 48,8)]⟩,
   ⟨address b.entry 16,fetchWidth (address b.entry 16) 16,[(.write,cell .linuxRV b 56,8)]⟩,
   ⟨address b.entry 18,fetchWidth (address b.entry 18) 18,[(.write,cell .linuxRV b 64,8)]⟩,
   ⟨address b.entry 20,fetchWidth (address b.entry 20) 20,[(.write,cell .linuxRV b 72,8)]⟩,
   ⟨address b.entry 22,fetchWidth (address b.entry 22) 22,[(.write,cell .linuxRV b 80,8)]⟩,
   ⟨address b.entry 24,fetchWidth (address b.entry 24) 24,[(.write,cell .linuxRV b 88,8)]⟩,
   ⟨address b.entry 26,fetchWidth (address b.entry 26) 26,[(.write,cell .linuxRV b 96,8)]⟩,
   ⟨address b.entry 28,fetchWidth (address b.entry 28) 28,[]⟩,
   ⟨address b.entry 30,fetchWidth (address b.entry 30) 30,[]⟩]

theorem initScope (e : Loaded l a) : Scoped .linuxRV a.b (initLog a.b) := by
  have g := e.geometry
  unfold initLog
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 2)
    (by change 2 + _ ≤ 1482; have := (fw 2).2;omega) (fw 2).1 (singleAccess
    (x := (.write,cell .linuxRV a.b 0,8))
    (show writes .linuxRV a.b (cell .linuxRV a.b 0) 8 from
      .inr (.inl (g.frameWord (off := 0) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 4)
    (by change 4 + _ ≤ 1482; have := (fw 4).2;omega) (fw 4).1 (singleAccess
    (x := (.write,cell .linuxRV a.b 8,8))
    (show writes .linuxRV a.b (cell .linuxRV a.b 8) 8 from
      .inr (.inl (g.frameWord (off := 8) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 6)
    (by change 6 + _ ≤ 1482; have := (fw 6).2;omega) (fw 6).1 (singleAccess
    (x := (.write,cell .linuxRV a.b 16,8))
    (show writes .linuxRV a.b (cell .linuxRV a.b 16) 8 from
      .inr (.inl (g.frameWord (off := 16) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 8)
    (by change 8 + _ ≤ 1482; have := (fw 8).2;omega) (fw 8).1 (singleAccess
    (x := (.write,cell .linuxRV a.b 24,8))
    (show writes .linuxRV a.b (cell .linuxRV a.b 24) 8 from
      .inr (.inl (g.frameWord (off := 24) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 10)
    (by change 10 + _ ≤ 1482; have := (fw 10).2;omega) (fw 10).1 (singleAccess
    (x := (.write,cell .linuxRV a.b 32,8))
    (show writes .linuxRV a.b (cell .linuxRV a.b 32) 8 from
      .inr (.inl (g.frameWord (off := 32) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 12)
    (by change 12 + _ ≤ 1482; have := (fw 12).2;omega) (fw 12).1 (singleAccess
    (x := (.write,cell .linuxRV a.b 40,8))
    (show writes .linuxRV a.b (cell .linuxRV a.b 40) 8 from
      .inr (.inl (g.frameWord (off := 40) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 14)
    (by change 14 + _ ≤ 1482; have := (fw 14).2;omega) (fw 14).1 (singleAccess
    (x := (.write,cell .linuxRV a.b 48,8))
    (show writes .linuxRV a.b (cell .linuxRV a.b 48) 8 from
      .inr (.inl (g.frameWord (off := 48) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 16)
    (by change 16 + _ ≤ 1482; have := (fw 16).2;omega) (fw 16).1 (singleAccess
    (x := (.write,cell .linuxRV a.b 56,8))
    (show writes .linuxRV a.b (cell .linuxRV a.b 56) 8 from
      .inr (.inl (g.frameWord (off := 56) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 18)
    (by change 18 + _ ≤ 1482; have := (fw 18).2;omega) (fw 18).1 (singleAccess
    (x := (.write,cell .linuxRV a.b 64,8))
    (show writes .linuxRV a.b (cell .linuxRV a.b 64) 8 from
      .inr (.inl (g.frameWord (off := 64) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 20)
    (by change 20 + _ ≤ 1482; have := (fw 20).2;omega) (fw 20).1 (singleAccess
    (x := (.write,cell .linuxRV a.b 72,8))
    (show writes .linuxRV a.b (cell .linuxRV a.b 72) 8 from
      .inr (.inl (g.frameWord (off := 72) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 22)
    (by change 22 + _ ≤ 1482; have := (fw 22).2;omega) (fw 22).1 (singleAccess
    (x := (.write,cell .linuxRV a.b 80,8))
    (show writes .linuxRV a.b (cell .linuxRV a.b 80) 8 from
      .inr (.inl (g.frameWord (off := 80) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 24)
    (by change 24 + _ ≤ 1482; have := (fw 24).2;omega) (fw 24).1 (singleAccess
    (x := (.write,cell .linuxRV a.b 88,8))
    (show writes .linuxRV a.b (cell .linuxRV a.b 88) 8 from
      .inr (.inl (g.frameWord (off := 88) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 26)
    (by change 26 + _ ≤ 1482; have := (fw 26).2;omega) (fw 26).1 (singleAccess
    (x := (.write,cell .linuxRV a.b 96,8))
    (show writes .linuxRV a.b (cell .linuxRV a.b 96) 8 from
      .inr (.inl (g.frameWord (off := 96) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 28)
    (by change 28 + _ ≤ 1482; have := (fw 28).2;omega) (fw 28).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 30)
    (by change 30 + _ ≤ 1482; have := (fw 30).2;omega) (fw 30).1 noAccess) ?_
  exact Scoped.empty

theorem prologue (e : Loaded l a) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c
      (.step (observe a.b.entry 0 a.initial) :: (initLog a.b).map Observation.step) a.initial t ∧
    At (a := a) l t 32 ∧ Installed .linuxRV a.b (bytes a a.initial) (bytes a t)
      (saved a.initial) ∧
    HasWord t 2 (a.b.fp .linuxRV) ∧ HasWord t 9 a.b.connection ∧
    HasWord t 10 a.b.start ∧ HasWord t 11 a.b.stop ∧ HasWord t 26 a.b.work ∧
    HasWord t 18 a.b.tls ∧ HasWord t 25 a.b.stateBase ∧ HasWord t 20 a.b.stop ∧ HasWord t 21 0 := by
  have g := e.geometry
  let u1 := put (pushed a.b a.initial) .PC (a.b.entry+2)
  obtain ⟨r0,f1,sp,pc,_⟩ := beginFrame e c
  have p1 : At (a := a) l u1 2 := by
    refine ⟨?_,f1⟩
    rw [address,← e.located.entry]; exact pc
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := sp
  have b0 := Installed.start .linuxRV a.b (bytes a a.initial)
  have prior1 : HasWord u1 1 (reg a.initial .x1) := by
    have live : (a.initial.regs.get? .x1).isSome := by rw [e.returning];rfl
    change u1.regs.get? .x1 = some (reg a.initial .x1)
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x1 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x1 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x1 ≠ .nextPC)]
    unfold reg
    cases h : a.initial.regs.get? .x1 <;> simp [h] at live ⊢
  have src1 : HasWord u1 1 (reg a.initial .x1) := by
    exact prior1
  have ok1 := wordSlot (a := a) g (d := 0) (by decide) (by decide)
  let u2 := storeStep l.actualEntry 2 u1 (a.physical (cell .linuxRV a.b 0)) 8
    (((reg a.initial .x1) : Address).setWidth (8*8))
  obtain ⟨r1,p2⟩ := one_store8 e p1 (base := 2) (src := 1) (by decide +kernel)
    (atInit1 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (reg a.initial .x1) (cell .linuxRV a.b 0) sp1 src1 0 rfl rfl ok1.1 ok1.1.2.1
  change At (a := a) l u2 4 at p2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.storeKeep
  have m1 : bytes a u2 = written (bytes a u1) (cell .linuxRV a.b 0) (reg a.initial .x1) :=
    slot_store (off := 2) (w := (reg a.initial .x1)) (s := u1) e ok1
  have b1 := b0.push g (i := 0) (by decide) (by decide) (by simp) m1
  have path1 := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 2,
    fetchWidth (address l.actualEntry 2) 2,[(.write,reg u1 .x2,8)]⟩] u1 u2 at path1
  rw [← e.located.entry,reg2 sp1] at path1
  rw [show a.b.fp .linuxRV = cell .linuxRV a.b 0 by simp [cell]] at path1
  have prior2 : HasWord u1 8 (reg a.initial .x8) := by
    have live : (a.initial.regs.get? .x8).isSome := e.registers _ (by simp)
    change u1.regs.get? .x8 = some (reg a.initial .x8)
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x8 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x8 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x8 ≠ .nextPC)]
    unfold reg
    cases h : a.initial.regs.get? .x8 <;> simp [h] at live ⊢
  have src2 : HasWord u2 8 (reg a.initial .x8) := by
    apply HasWord.storeKeep
    exact prior2
  have ok2 := wordSlot (a := a) g (d := 8) (by decide) (by decide)
  let u3 := storeStep l.actualEntry 4 u2 (a.physical (cell .linuxRV a.b 8)) 8
    (((reg a.initial .x8) : Address).setWidth (8*8))
  obtain ⟨r2,p3⟩ := one_store8 e p2 (base := 2) (src := 8) (by decide +kernel)
    (atInit2 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (reg a.initial .x8) (cell .linuxRV a.b 8) sp2 src2 8 rfl rfl ok2.1 ok2.1.2.1
  change At (a := a) l u3 6 at p3
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := sp2.storeKeep
  have m2 : bytes a u3 = written (bytes a u2) (cell .linuxRV a.b 8) (reg a.initial .x8) :=
    slot_store (off := 4) (w := (reg a.initial .x8)) (s := u2) e ok2
  have b2 := b1.push g (i := 8) (by decide) (by decide) (by simp) m2
  have path2 := r2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 4,
    fetchWidth (address l.actualEntry 4) 4,[(.write,reg u2 .x2 + 8,8)]⟩] u2 u3 at path2
  rw [← e.located.entry,reg2 sp2] at path2
  have prior3 : HasWord u1 9 (reg a.initial .x9) := by
    have live : (a.initial.regs.get? .x9).isSome := e.registers _ (by simp)
    change u1.regs.get? .x9 = some (reg a.initial .x9)
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x9 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x9 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x9 ≠ .nextPC)]
    unfold reg
    cases h : a.initial.regs.get? .x9 <;> simp [h] at live ⊢
  have src3 : HasWord u3 9 (reg a.initial .x9) := by
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    exact prior3
  have ok3 := wordSlot (a := a) g (d := 16) (by decide) (by decide)
  let u4 := storeStep l.actualEntry 6 u3 (a.physical (cell .linuxRV a.b 16)) 8
    (((reg a.initial .x9) : Address).setWidth (8*8))
  obtain ⟨r3,p4⟩ := one_store8 e p3 (base := 2) (src := 9) (by decide +kernel)
    (atInit3 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (reg a.initial .x9) (cell .linuxRV a.b 16) sp3 src3 16 rfl rfl ok3.1 ok3.1.2.1
  change At (a := a) l u4 8 at p4
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := sp3.storeKeep
  have m3 : bytes a u4 = written (bytes a u3) (cell .linuxRV a.b 16) (reg a.initial .x9) :=
    slot_store (off := 6) (w := (reg a.initial .x9)) (s := u3) e ok3
  have b3 := b2.push g (i := 16) (by decide) (by decide) (by simp) m3
  have path3 := r3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 6,
    fetchWidth (address l.actualEntry 6) 6,[(.write,reg u3 .x2 + 16,8)]⟩] u3 u4 at path3
  rw [← e.located.entry,reg2 sp3] at path3
  have prior4 : HasWord u1 18 (reg a.initial .x18) := by
    have live : (a.initial.regs.get? .x18).isSome := e.registers _ (by simp)
    change u1.regs.get? .x18 = some (reg a.initial .x18)
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x18 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x18 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x18 ≠ .nextPC)]
    unfold reg
    cases h : a.initial.regs.get? .x18 <;> simp [h] at live ⊢
  have src4 : HasWord u4 18 (reg a.initial .x18) := by
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    exact prior4
  have ok4 := wordSlot (a := a) g (d := 24) (by decide) (by decide)
  let u5 := storeStep l.actualEntry 8 u4 (a.physical (cell .linuxRV a.b 24)) 8
    (((reg a.initial .x18) : Address).setWidth (8*8))
  obtain ⟨r4,p5⟩ := one_store8 e p4 (base := 2) (src := 18) (by decide +kernel)
    (atInit4 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (reg a.initial .x18) (cell .linuxRV a.b 24) sp4 src4 24 rfl rfl ok4.1 ok4.1.2.1
  change At (a := a) l u5 10 at p5
  have sp5 : HasWord u5 2 (a.b.fp .linuxRV) := sp4.storeKeep
  have m4 : bytes a u5 = written (bytes a u4) (cell .linuxRV a.b 24) (reg a.initial .x18) :=
    slot_store (off := 8) (w := (reg a.initial .x18)) (s := u4) e ok4
  have b4 := b3.push g (i := 24) (by decide) (by decide) (by simp) m4
  have path4 := r4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 8,
    fetchWidth (address l.actualEntry 8) 8,[(.write,reg u4 .x2 + 24,8)]⟩] u4 u5 at path4
  rw [← e.located.entry,reg2 sp4] at path4
  have prior5 : HasWord u1 19 (reg a.initial .x19) := by
    have live : (a.initial.regs.get? .x19).isSome := e.registers _ (by simp)
    change u1.regs.get? .x19 = some (reg a.initial .x19)
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x19 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x19 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x19 ≠ .nextPC)]
    unfold reg
    cases h : a.initial.regs.get? .x19 <;> simp [h] at live ⊢
  have src5 : HasWord u5 19 (reg a.initial .x19) := by
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    exact prior5
  have ok5 := wordSlot (a := a) g (d := 32) (by decide) (by decide)
  let u6 := storeStep l.actualEntry 10 u5 (a.physical (cell .linuxRV a.b 32)) 8
    (((reg a.initial .x19) : Address).setWidth (8*8))
  obtain ⟨r5,p6⟩ := one_store8 e p5 (base := 2) (src := 19) (by decide +kernel)
    (atInit5 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (reg a.initial .x19) (cell .linuxRV a.b 32) sp5 src5 32 rfl rfl ok5.1 ok5.1.2.1
  change At (a := a) l u6 12 at p6
  have sp6 : HasWord u6 2 (a.b.fp .linuxRV) := sp5.storeKeep
  have m5 : bytes a u6 = written (bytes a u5) (cell .linuxRV a.b 32) (reg a.initial .x19) :=
    slot_store (off := 10) (w := (reg a.initial .x19)) (s := u5) e ok5
  have b5 := b4.push g (i := 32) (by decide) (by decide) (by simp) m5
  have path5 := r5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 10,
    fetchWidth (address l.actualEntry 10) 10,[(.write,reg u5 .x2 + 32,8)]⟩] u5 u6 at path5
  rw [← e.located.entry,reg2 sp5] at path5
  have prior6 : HasWord u1 20 (reg a.initial .x20) := by
    have live : (a.initial.regs.get? .x20).isSome := e.registers _ (by simp)
    change u1.regs.get? .x20 = some (reg a.initial .x20)
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x20 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x20 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x20 ≠ .nextPC)]
    unfold reg
    cases h : a.initial.regs.get? .x20 <;> simp [h] at live ⊢
  have src6 : HasWord u6 20 (reg a.initial .x20) := by
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    exact prior6
  have ok6 := wordSlot (a := a) g (d := 40) (by decide) (by decide)
  let u7 := storeStep l.actualEntry 12 u6 (a.physical (cell .linuxRV a.b 40)) 8
    (((reg a.initial .x20) : Address).setWidth (8*8))
  obtain ⟨r6,p7⟩ := one_store8 e p6 (base := 2) (src := 20) (by decide +kernel)
    (atInit6 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (reg a.initial .x20) (cell .linuxRV a.b 40) sp6 src6 40 rfl rfl ok6.1 ok6.1.2.1
  change At (a := a) l u7 14 at p7
  have sp7 : HasWord u7 2 (a.b.fp .linuxRV) := sp6.storeKeep
  have m6 : bytes a u7 = written (bytes a u6) (cell .linuxRV a.b 40) (reg a.initial .x20) :=
    slot_store (off := 12) (w := (reg a.initial .x20)) (s := u6) e ok6
  have b6 := b5.push g (i := 40) (by decide) (by decide) (by simp) m6
  have path6 := r6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 12,
    fetchWidth (address l.actualEntry 12) 12,[(.write,reg u6 .x2 + 40,8)]⟩] u6 u7 at path6
  rw [← e.located.entry,reg2 sp6] at path6
  have prior7 : HasWord u1 21 (reg a.initial .x21) := by
    have live : (a.initial.regs.get? .x21).isSome := e.registers _ (by simp)
    change u1.regs.get? .x21 = some (reg a.initial .x21)
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x21 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x21 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x21 ≠ .nextPC)]
    unfold reg
    cases h : a.initial.regs.get? .x21 <;> simp [h] at live ⊢
  have src7 : HasWord u7 21 (reg a.initial .x21) := by
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    exact prior7
  have ok7 := wordSlot (a := a) g (d := 48) (by decide) (by decide)
  let u8 := storeStep l.actualEntry 14 u7 (a.physical (cell .linuxRV a.b 48)) 8
    (((reg a.initial .x21) : Address).setWidth (8*8))
  obtain ⟨r7,p8⟩ := one_store8 e p7 (base := 2) (src := 21) (by decide +kernel)
    (atInit7 u7 (e.controls _ p7.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (reg a.initial .x21) (cell .linuxRV a.b 48) sp7 src7 48 rfl rfl ok7.1 ok7.1.2.1
  change At (a := a) l u8 16 at p8
  have sp8 : HasWord u8 2 (a.b.fp .linuxRV) := sp7.storeKeep
  have m7 : bytes a u8 = written (bytes a u7) (cell .linuxRV a.b 48) (reg a.initial .x21) :=
    slot_store (off := 14) (w := (reg a.initial .x21)) (s := u7) e ok7
  have b7 := b6.push g (i := 48) (by decide) (by decide) (by simp) m7
  have path7 := r7.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 14,
    fetchWidth (address l.actualEntry 14) 14,[(.write,reg u7 .x2 + 48,8)]⟩] u7 u8 at path7
  rw [← e.located.entry,reg2 sp7] at path7
  have prior8 : HasWord u1 22 (reg a.initial .x22) := by
    have live : (a.initial.regs.get? .x22).isSome := e.registers _ (by simp)
    change u1.regs.get? .x22 = some (reg a.initial .x22)
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x22 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x22 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x22 ≠ .nextPC)]
    unfold reg
    cases h : a.initial.regs.get? .x22 <;> simp [h] at live ⊢
  have src8 : HasWord u8 22 (reg a.initial .x22) := by
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    exact prior8
  have ok8 := wordSlot (a := a) g (d := 56) (by decide) (by decide)
  let u9 := storeStep l.actualEntry 16 u8 (a.physical (cell .linuxRV a.b 56)) 8
    (((reg a.initial .x22) : Address).setWidth (8*8))
  obtain ⟨r8,p9⟩ := one_store8 e p8 (base := 2) (src := 22) (by decide +kernel)
    (atInit8 u8 (e.controls _ p8.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (reg a.initial .x22) (cell .linuxRV a.b 56) sp8 src8 56 rfl rfl ok8.1 ok8.1.2.1
  change At (a := a) l u9 18 at p9
  have sp9 : HasWord u9 2 (a.b.fp .linuxRV) := sp8.storeKeep
  have m8 : bytes a u9 = written (bytes a u8) (cell .linuxRV a.b 56) (reg a.initial .x22) :=
    slot_store (off := 16) (w := (reg a.initial .x22)) (s := u8) e ok8
  have b8 := b7.push g (i := 56) (by decide) (by decide) (by simp) m8
  have path8 := r8.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 16,
    fetchWidth (address l.actualEntry 16) 16,[(.write,reg u8 .x2 + 56,8)]⟩] u8 u9 at path8
  rw [← e.located.entry,reg2 sp8] at path8
  have prior9 : HasWord u1 23 (reg a.initial .x23) := by
    have live : (a.initial.regs.get? .x23).isSome := e.registers _ (by simp)
    change u1.regs.get? .x23 = some (reg a.initial .x23)
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x23 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x23 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x23 ≠ .nextPC)]
    unfold reg
    cases h : a.initial.regs.get? .x23 <;> simp [h] at live ⊢
  have src9 : HasWord u9 23 (reg a.initial .x23) := by
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    exact prior9
  have ok9 := wordSlot (a := a) g (d := 64) (by decide) (by decide)
  let u10 := storeStep l.actualEntry 18 u9 (a.physical (cell .linuxRV a.b 64)) 8
    (((reg a.initial .x23) : Address).setWidth (8*8))
  obtain ⟨r9,p10⟩ := one_store8 e p9 (base := 2) (src := 23) (by decide +kernel)
    (atInit9 u9 (e.controls _ p9.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (reg a.initial .x23) (cell .linuxRV a.b 64) sp9 src9 64 rfl rfl ok9.1 ok9.1.2.1
  change At (a := a) l u10 20 at p10
  have sp10 : HasWord u10 2 (a.b.fp .linuxRV) := sp9.storeKeep
  have m9 : bytes a u10 = written (bytes a u9) (cell .linuxRV a.b 64) (reg a.initial .x23) :=
    slot_store (off := 18) (w := (reg a.initial .x23)) (s := u9) e ok9
  have b9 := b8.push g (i := 64) (by decide) (by decide) (by simp) m9
  have path9 := r9.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 18,
    fetchWidth (address l.actualEntry 18) 18,[(.write,reg u9 .x2 + 64,8)]⟩] u9 u10 at path9
  rw [← e.located.entry,reg2 sp9] at path9
  have prior10 : HasWord u1 24 (reg a.initial .x24) := by
    have live : (a.initial.regs.get? .x24).isSome := e.registers _ (by simp)
    change u1.regs.get? .x24 = some (reg a.initial .x24)
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x24 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x24 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x24 ≠ .nextPC)]
    unfold reg
    cases h : a.initial.regs.get? .x24 <;> simp [h] at live ⊢
  have src10 : HasWord u10 24 (reg a.initial .x24) := by
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    exact prior10
  have ok10 := wordSlot (a := a) g (d := 72) (by decide) (by decide)
  let u11 := storeStep l.actualEntry 20 u10 (a.physical (cell .linuxRV a.b 72)) 8
    (((reg a.initial .x24) : Address).setWidth (8*8))
  obtain ⟨r10,p11⟩ := one_store8 e p10 (base := 2) (src := 24) (by decide +kernel)
    (atInit10 u10 (e.controls _ p10.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (reg a.initial .x24) (cell .linuxRV a.b 72) sp10 src10 72 rfl rfl ok10.1 ok10.1.2.1
  change At (a := a) l u11 22 at p11
  have sp11 : HasWord u11 2 (a.b.fp .linuxRV) := sp10.storeKeep
  have m10 : bytes a u11 = written (bytes a u10) (cell .linuxRV a.b 72) (reg a.initial .x24) :=
    slot_store (off := 20) (w := (reg a.initial .x24)) (s := u10) e ok10
  have b10 := b9.push g (i := 72) (by decide) (by decide) (by simp) m10
  have path10 := r10.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 20,
    fetchWidth (address l.actualEntry 20) 20,[(.write,reg u10 .x2 + 72,8)]⟩] u10 u11 at path10
  rw [← e.located.entry,reg2 sp10] at path10
  have prior11 : HasWord u1 25 (reg a.initial .x25) := by
    have live : (a.initial.regs.get? .x25).isSome := e.registers _ (by simp)
    change u1.regs.get? .x25 = some (reg a.initial .x25)
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x25 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x25 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x25 ≠ .nextPC)]
    unfold reg
    cases h : a.initial.regs.get? .x25 <;> simp [h] at live ⊢
  have src11 : HasWord u11 25 (reg a.initial .x25) := by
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
    exact prior11
  have ok11 := wordSlot (a := a) g (d := 80) (by decide) (by decide)
  let u12 := storeStep l.actualEntry 22 u11 (a.physical (cell .linuxRV a.b 80)) 8
    (((reg a.initial .x25) : Address).setWidth (8*8))
  obtain ⟨r11,p12⟩ := one_store8 e p11 (base := 2) (src := 25) (by decide +kernel)
    (atInit11 u11 (e.controls _ p11.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (reg a.initial .x25) (cell .linuxRV a.b 80) sp11 src11 80 rfl rfl ok11.1 ok11.1.2.1
  change At (a := a) l u12 24 at p12
  have sp12 : HasWord u12 2 (a.b.fp .linuxRV) := sp11.storeKeep
  have m11 : bytes a u12 = written (bytes a u11) (cell .linuxRV a.b 80) (reg a.initial .x25) :=
    slot_store (off := 22) (w := (reg a.initial .x25)) (s := u11) e ok11
  have b11 := b10.push g (i := 80) (by decide) (by decide) (by simp) m11
  have path11 := r11.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 22,
    fetchWidth (address l.actualEntry 22) 22,[(.write,reg u11 .x2 + 80,8)]⟩] u11 u12 at path11
  rw [← e.located.entry,reg2 sp11] at path11
  have prior12 : HasWord u1 26 (reg a.initial .x26) := by
    have live : (a.initial.regs.get? .x26).isSome := e.registers _ (by simp)
    change u1.regs.get? .x26 = some (reg a.initial .x26)
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x26 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x26 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x26 ≠ .nextPC)]
    unfold reg
    cases h : a.initial.regs.get? .x26 <;> simp [h] at live ⊢
  have src12 : HasWord u12 26 (reg a.initial .x26) := by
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
    apply HasWord.storeKeep
    exact prior12
  have ok12 := wordSlot (a := a) g (d := 88) (by decide) (by decide)
  let u13 := storeStep l.actualEntry 24 u12 (a.physical (cell .linuxRV a.b 88)) 8
    (((reg a.initial .x26) : Address).setWidth (8*8))
  obtain ⟨r12,p13⟩ := one_store8 e p12 (base := 2) (src := 26) (by decide +kernel)
    (atInit12 u12 (e.controls _ p12.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (reg a.initial .x26) (cell .linuxRV a.b 88) sp12 src12 88 rfl rfl ok12.1 ok12.1.2.1
  change At (a := a) l u13 26 at p13
  have sp13 : HasWord u13 2 (a.b.fp .linuxRV) := sp12.storeKeep
  have m12 : bytes a u13 = written (bytes a u12) (cell .linuxRV a.b 88) (reg a.initial .x26) :=
    slot_store (off := 24) (w := (reg a.initial .x26)) (s := u12) e ok12
  have b12 := b11.push g (i := 88) (by decide) (by decide) (by simp) m12
  have path12 := r12.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 24,
    fetchWidth (address l.actualEntry 24) 24,[(.write,reg u12 .x2 + 88,8)]⟩] u12 u13 at path12
  rw [← e.located.entry,reg2 sp12] at path12
  have prior13 : HasWord u1 27 (reg a.initial .x27) := by
    have live : (a.initial.regs.get? .x27).isSome := e.registers _ (by simp)
    change u1.regs.get? .x27 = some (reg a.initial .x27)
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x27 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x27 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x27 ≠ .nextPC)]
    unfold reg
    cases h : a.initial.regs.get? .x27 <;> simp [h] at live ⊢
  have src13 : HasWord u13 27 (reg a.initial .x27) := by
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
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    exact prior13
  have ok13 := wordSlot (a := a) g (d := 96) (by decide) (by decide)
  let u14 := storeStep l.actualEntry 26 u13 (a.physical (cell .linuxRV a.b 96)) 8
    (((reg a.initial .x27) : Address).setWidth (8*8))
  obtain ⟨r13,p14⟩ := one_store8 e p13 (base := 2) (src := 27) (by decide +kernel)
    (atInit13 u13 (e.controls _ p13.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (reg a.initial .x27) (cell .linuxRV a.b 96) sp13 src13 96 rfl rfl ok13.1 ok13.1.2.1
  change At (a := a) l u14 28 at p14
  have sp14 : HasWord u14 2 (a.b.fp .linuxRV) := sp13.storeKeep
  have m13 : bytes a u14 = written (bytes a u13) (cell .linuxRV a.b 96) (reg a.initial .x27) :=
    slot_store (off := 26) (w := (reg a.initial .x27)) (s := u13) e ok13
  have b13 := b12.push g (i := 96) (by decide) (by decide) (by simp) m13
  have path13 := r13.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 26,
    fetchWidth (address l.actualEntry 26) 26,[(.write,reg u13 .x2 + 96,8)]⟩] u13 u14 at path13
  rw [← e.located.entry,reg2 sp13] at path13
  have arg14 : HasWord u1 11 a.b.stop := by
    change u1.regs.get? .x11 = some a.b.stop
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x11 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x11 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x11 ≠ .nextPC)]
    exact e.stop
  have src14 : HasWord u14 11 a.b.stop := by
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
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    exact arg14
  obtain ⟨r14,p15⟩ := one_add e p14 (lhs := 0) (rhs := 11) (dst := 20) (by decide +kernel)
    (atInit14 u14 (e.controls _ p14.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) 0 _ rfl src14 rfl
  rw [show (0 : Address) + a.b.stop = a.b.stop by simp] at r14 p15
  let u15 := regStep l.actualEntry 28 u14 20 a.b.stop
  change At (a := a) l u15 30 at p15
  have v14 : HasWord u15 20 a.b.stop := word_set (validReg _ (by decide)) _
  have sp15 : HasWord u15 2 (a.b.fp .linuxRV) := sp14.regKeep (by decide)
  have path14 := r14.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 28,
    fetchWidth (address l.actualEntry 28) 28,[]⟩] u14 u15 at path14
  rw [← e.located.entry] at path14
  obtain ⟨r15,p16⟩ := one_reg e p15 (n := 21) (by decide +kernel)
    (atInit15 u15 (e.controls _ p15.frame).2.1) (validReg _ (by decide)) 0
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u16 := regStep l.actualEntry 30 u15 21 0
  change At (a := a) l u16 32 at p16
  have v15 : HasWord u16 21 0 := word_set (validReg _ (by decide)) _
  have sp16 : HasWord u16 2 (a.b.fp .linuxRV) := sp15.regKeep (by decide)
  have path15 := r15.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 30,
    fetchWidth (address l.actualEntry 30) 30,[]⟩] u15 u16 at path15
  rw [← e.located.entry] at path15
  have last9 : HasWord u16 9 a.b.connection := by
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
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    change u1.regs.get? .x9 = some a.b.connection
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x9 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x9 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x9 ≠ .nextPC)]
    exact e.connection
  have last10 : HasWord u16 10 a.b.start := by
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
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    change u1.regs.get? .x10 = some a.b.start
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x10 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)]
    exact e.start
  have last11 : HasWord u16 11 a.b.stop := by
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
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    change u1.regs.get? .x11 = some a.b.stop
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x11 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x11 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x11 ≠ .nextPC)]
    exact e.stop
  have last26 : HasWord u16 26 a.b.work := by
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
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    change u1.regs.get? .x26 = some a.b.work
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x26 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x26 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x26 ≠ .nextPC)]
    exact e.work
  have last18 : HasWord u16 18 a.b.tls := by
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
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    change u1.regs.get? .x18 = some a.b.tls
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x18 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x18 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x18 ≠ .nextPC)]
    exact e.tls
  have last25 : HasWord u16 25 a.b.stateBase := by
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
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    change u1.regs.get? .x25 = some a.b.stateBase
    simp only [u1,pushed,read_put_other _ _ _ _ (by decide : Register.x25 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x25 ≠ .x2),
      read_put_other _ _ _ _ (by decide : Register.x25 ≠ .nextPC)]
    exact e.stateBase
  have tail : Path engine .linuxRV a.b (initLog a.b) u1 u16 :=
    path1.append (path2.append (path3.append (path4.append (path5.append (path6.append (path7.append (path8.append (path9.append (path10.append (path11.append (path12.append (path13.append (path14.append (path15))))))))))))))
  exact ⟨u16,.append r0 (.block tail (initScope e)),p16,b13,sp16,last9,last10,last11,last26,last18,last25,
    v14.regKeep (by decide),v15⟩

end Quic.OnClientHello.RISCV64
