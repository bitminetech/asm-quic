import Proofs.QuicCertExtsRISCV64TakeThree

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



variable {d : Target} {i start : Nat} {critical : Bool}
variable {x y z : UInt8}

structure ForPolicy (a : Invocation) (s : RAMMachine) (pc : Nat) (d : Target) (i : Nat) : Prop where
  ready : Ready a s pc i (d.count+1)
  limit : HasWord s 20 (BitVec.ofNat 64 d.stop)

def preparePolicyLog (b : Buffers)  : List Event :=
  [⟨b.entry + 516,4,[(.write,b.slot .linuxRV 64,1)]⟩,
   ⟨b.entry + 520,4,[(.write,b.slot .linuxRV 65,1)]⟩,
   ⟨b.entry + 524,4,[(.write,b.slot .linuxRV 66,1)]⟩,
   ⟨b.entry + 528,4,[(.write,b.slot .linuxRV 72,8)]⟩]

theorem preparePolicyScope (e : Loaded load a) :
    Scoped .linuxRV a.b (preparePolicyLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 516) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.slot .linuxRV 64,1) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 520) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.slot .linuxRV 65,1) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 524) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.slot .linuxRV 66,1) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 528) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.slot .linuxRV 72,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  exact Scoped.empty

theorem preparePolicy (e : Loaded load a) (c : Triple a s d i x y z) :
    ∃ t, Runs a (preparePolicyLog a.b) s t ∧
      bytes a t = policyBuffer .linuxRV a.b (bytes a s) x y z ∧
      ForPolicy a t 530 d i := by
  have h := c.ready.active
  have b := c.ready
  have g := e.geometry
  have delta : LocalChange .linuxRV a.b (bytes a s) (policyBuffer .linuxRV a.b (bytes a s) x y z) := by
    intro j ne
    have := (policyBuffer_ok g _ x y z).1 j ne
    unfold workStart;omega
  have p180 : At (a := a) load s 516 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have cell0 := (g.slotInside (off := 64) (n := 1) (by decide) (by decide)).1
  have sp0 : HasWord s 2 (frameBase a.b) := h.stack
  have ptr0 : frameBase a.b+176 = a.b.slot .linuxRV 64 := slotAt a.b 64
  have val0 : HasWord s 6 (x.toBitVec.setWidth 64) := c.first
  have align0 : (a.b.slot .linuxRV 64).toNat % 1 = 0 := by
    rw [g.stageOffset (by decide)];have := g.facts.alignment;omega
  have ok0 : canWrite a.b (a.b.slot .linuxRV 64) 1 :=
    ⟨.inl rfl,align0,.inr cell0⟩
  obtain ⟨r180,p181⟩ := one_store1 e p180 (by decide) (base := 2) (src := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ sp0 val0 176 rfl ptr0 ok0 align0
  let u181 := storeStep load.actualEntry 516 s (a.physical (a.b.slot .linuxRV 64)) 1 ((x.toBitVec.setWidth 64).setWidth 8)
  change At (a := a) load u181 520 at p181
  have see0 := reg2 sp0
  obtain ⟨f0,m0⟩ := saveByte e (off := 516) (x := x) (t := u181) cell0
    h.frame p181.frame (by unfold u181;simp)
  have cell1 := (g.slotInside (off := 65) (n := 1) (by decide) (by decide)).1
  have sp1 : HasWord u181 2 (frameBase a.b) := h.stack.storeKeep
  have ptr1 : frameBase a.b+177 = a.b.slot .linuxRV 65 := slotAt a.b 65
  have val1 : HasWord u181 7 (y.toBitVec.setWidth 64) := c.second.storeKeep
  have align1 : (a.b.slot .linuxRV 65).toNat % 1 = 0 := by
    rw [g.stageOffset (by decide)];have := g.facts.alignment;omega
  have ok1 : canWrite a.b (a.b.slot .linuxRV 65) 1 :=
    ⟨.inl rfl,align1,.inr cell1⟩
  obtain ⟨r181,p182⟩ := one_store1 e p181 (by decide) (base := 2) (src := 7)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ sp1 val1 177 rfl ptr1 ok1 align1
  let u182 := storeStep load.actualEntry 520 u181 (a.physical (a.b.slot .linuxRV 65)) 1 ((y.toBitVec.setWidth 64).setWidth 8)
  change At (a := a) load u182 524 at p182
  have see1 := reg2 sp1
  obtain ⟨f1,m1⟩ := saveByte e (off := 520) (x := y) (t := u182) cell1
    f0 p182.frame (by unfold u182;simp)
  have cell2 := (g.slotInside (off := 66) (n := 1) (by decide) (by decide)).1
  have sp2 : HasWord u182 2 (frameBase a.b) := h.stack.storeKeep.storeKeep
  have ptr2 : frameBase a.b+178 = a.b.slot .linuxRV 66 := slotAt a.b 66
  have val2 : HasWord u182 28 (z.toBitVec.setWidth 64) := c.third.storeKeep.storeKeep
  have align2 : (a.b.slot .linuxRV 66).toNat % 1 = 0 := by
    rw [g.stageOffset (by decide)];have := g.facts.alignment;omega
  have ok2 : canWrite a.b (a.b.slot .linuxRV 66) 1 :=
    ⟨.inl rfl,align2,.inr cell2⟩
  obtain ⟨r182,p183⟩ := one_store1 e p182 (by decide) (base := 2) (src := 28)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ sp2 val2 178 rfl ptr2 ok2 align2
  let u183 := storeStep load.actualEntry 524 u182 (a.physical (a.b.slot .linuxRV 66)) 1 ((z.toBitVec.setWidth 64).setWidth 8)
  change At (a := a) load u183 528 at p183
  have see2 := reg2 sp2
  obtain ⟨f2,m2⟩ := saveByte e (off := 524) (x := z) (t := u183) cell2
    f1 p183.frame (by unfold u183;simp)
  have cell3 := (g.slotInside (off := 72) (n := 8) (by decide) (by decide)).1
  have sp3 : HasWord u183 2 (frameBase a.b) := h.stack.storeKeep.storeKeep.storeKeep
  have ptr3 : frameBase a.b+184 = a.b.slot .linuxRV 72 := slotAt a.b 72
  have val3 : HasWord u183 24 (3#64) := c.widthWord.storeKeep.storeKeep.storeKeep
  have align3 : (a.b.slot .linuxRV 72).toNat % 8 = 0 := by
    rw [g.stageOffset (by decide)];have := g.facts.alignment;omega
  have ok3 : canWrite a.b (a.b.slot .linuxRV 72) 8 :=
    ⟨.inr (.inr (.inr rfl)),align3,.inr cell3⟩
  obtain ⟨r183,p184⟩ := one_store8 e p183 (by decide) (base := 2) (src := 24)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ sp3 val3 184 rfl ptr3 ok3 align3
  let u184 := storeStep load.actualEntry 528 u183 (a.physical (a.b.slot .linuxRV 72)) 8 ((3#64).setWidth 64)
  change At (a := a) load u184 530 at p184
  have see3 := reg2 sp3
  obtain ⟨f3,m3⟩ := store_at e f2 p184.frame ok3 (off := 528) (w := 3) rfl
  have path := r180.append (r181.append (r182.append (r183)))
  simp only [observe,e.width,see0,see1,see2,see3,ptr0,ptr1,ptr2,ptr3,List.cons_append,List.nil_append] at path
  have eq : bytes a u184 = policyBuffer .linuxRV a.b (bytes a s) x y z := by
    rw [m3,m2,m1,m0];rfl
  rw [←eq] at delta
  have bank := bank_update e h.bank delta
  have save : Kept s u184 := by
    constructor <;> intro v hv <;> exact hv.storeKeep.storeKeep.storeKeep.storeKeep
  have live := save.live (pc := 530) h (by rw [e.link.current];exact p184.pc) f3 bank
  refine ⟨u184,?_,eq,save.ready b live,save.limit _ c.limit⟩
  unfold preparePolicyLog;rw [e.link.current];exact path

end Quic.CertExts.RISCV64
