import Proofs.QuicRecvPNRISCV64LeafCopy

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 250000

structure SlotSite (im : Image) (off : Nat) where
  index : GPR
  first : GPR
  result : GPR
  indexNext : index.reg ≠ .nextPC
  firstPC : first.reg ≠ .PC
  firstNext : first.reg ≠ .nextPC
  resultPC : result.reg ≠ .PC
  resultNext : result.reg ≠ .nextPC
  resultScratch : ScratchRegister result.reg
  resultSP : x2.reg ≠ result.reg
  resultSeen : x24.reg ≠ result.reg
  resultLink : x1.reg ≠ result.reg
  apart : first.reg ≠ result.reg
  site0 : off ∈ im.code.starts
  site1 : off + 4 ∈ im.code.starts
  row0 : im.atInstruction off = some (4, .SHIFTIOP (4,index.number,result.number,.SLLI))
  row1 : im.atInstruction (off + 4) = some (2, .RTYPE (first.number,result.number,result.number,.ADD))

def slotInsertCopy : SlotSite .insert 36 :=
  ⟨x15,x14,x16,by decide,by decide,by decide,by decide,by decide,by simp [x16, ScratchRegister],
    by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl⟩

def slotInsertPlace : SlotSite .insert 62 :=
  ⟨x11,x14,x16,by decide,by decide,by decide,by decide,by decide,by simp [x16, ScratchRegister],
    by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl⟩

def slotRemoveCopy : SlotSite .remove 26 :=
  ⟨x14,x13,x15,by decide,by decide,by decide,by decide,by decide,by simp [x15, ScratchRegister],
    by decide,by decide,by decide,by decide,by decide,by decide,rfl,rfl⟩

theorem leafSlot {l : Load .linuxRV} {g : Guest} {im : Image} {off link : Nat} {s : RAMMachine}
    (loaded : Loaded l g) (plan : SlotSite im off) (head : LeafFrame l g im off link s)
    (i : Nat) (bound : i < 12) (index : plan.index.has s (BitVec.ofNat 64 i))
    (first : plan.first.has s (addr g.layout.space.base 80)) :
    ∃ t, Fragment l g s [event (addr (im.base l) off) 4,event (addr (im.base l) (off + 4)) 2] [] t ∧
      LeafFrame l g im (off + 6) link t ∧ plan.result.has t (slot g i) ∧ bytesAt g t = bytesAt g s ∧
      ∀ (r : GPR) (v : Address), r.reg ≠ .PC → r.reg ≠ .nextPC → r.reg ≠ plan.result.reg →
        r.has s v → r.has t v := by
  let shift := (BitVec.ofNat 64 i) <<< (4 : Nat)
  let a := afterRegister plan.result s (addr (im.base l) off) 4 shift
  let t := afterRegister plan.result a (addr (im.base l) (off + 4)) 2 (slot g i)
  have step0 := shiftFourAt (width := 4) loaded head.site plan.index plan.result _ index
    plan.indexNext plan.resultNext plan.site0 plan.row0
  have ha : LeafFrame l g im (off + 4) link a := head.regular (width := 4) _ shift
    plan.resultScratch plan.resultSP plan.resultSeen plan.resultLink
  have aShift : plan.result.has a shift := afterRegisterKnown _ _ _ _ _ plan.resultPC
  have aFirst : plan.first.has a (addr g.layout.space.base 80) :=
    afterRegisterOther _ _ _ _ _ _ _ plan.firstPC plan.firstNext plan.apart first
  have step1 := addAt (width := 2) loaded ha.site plan.result plan.first plan.result _ _ aShift aFirst
    plan.resultNext plan.firstNext plan.resultNext plan.site1 plan.row1
  rw [show shift + addr g.layout.space.base 80 = slot g i from slotArithmetic g i bound] at step1
  refine ⟨t,step0.append step1,
    ha.regular (width := 2) _ _ plan.resultScratch plan.resultSP plan.resultSeen plan.resultLink,
    afterRegisterKnown _ _ _ _ _ plan.resultPC,rfl,?_⟩
  intro r v npc nn other hr
  exact afterRegisterOther _ _ _ _ _ _ _ npc nn other
    (afterRegisterOther _ _ _ _ _ _ _ npc nn other hr)

theorem slotPrevious {g : Guest} (i : Nat) (h : i > 0) :
    slot g i + sign_extend (m := 64) (-16 : BitVec 12) = slot g (i - 1) := by
  have next : addr (slot g (i - 1)) 16 = slot g i := by
    have e : i - 1 + 1 = i := by omega
    have step := slotStep g (i - 1) 0
    rw [e] at step
    simpa only [addr, BitVec.add_zero] using step
  rw [← next]
  change slot g (i - 1) + 16#64 + (-16 : BitVec 64) = _
  bv_omega

theorem slotPreviousHigh {g : Guest} (i : Nat) (h : i > 0) :
    slot g i + sign_extend (m := 64) (-8 : BitVec 12) = addr (slot g (i - 1)) 8 := by
  rw [← slotPrevious i h]
  change slot g i + (-8 : BitVec 64) = slot g i + (-16 : BitVec 64) + 8#64
  bv_omega

end Quic.RecvPN.RISCV64
