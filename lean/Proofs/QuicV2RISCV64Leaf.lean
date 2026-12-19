import Proofs.QuicV2RISCV64Body
import Proofs.QuicVgetRISCV64Baseline
import Proofs.QuicV2Decode

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

namespace Leaf
open Quic.Vget.RISCV64 (Entry Context available readByte selectedWidth)
variable {p c target : Address}

theorem scope (p : Address) (w : Nat) (ok : readable g p w)
    (allowed : (w = 8 → p = g.count ∨ p = slot g 120)) : leafScope g p w (.Load .Data) := by
  refine .inr ⟨rfl,?_⟩
  rcases ok with hc|hi|⟨hw,_⟩|hb
  · exact .inl hc
  · exact .inr (.inl hi)
  · rcases allowed hw with h|h
    · exact .inl ⟨h,hw⟩
    · exact .inr (.inr (.inl ⟨hw,h⟩))
  · exact .inr (.inr (.inr hb))

structure Args (g : Guest) (m : RAMMachine) (p c target : Address) : Prop where
  pc : m.regs.get? .PC = some g.leaf
  input : m.regs.get? .x10 = some p
  cap : m.regs.get? .x11 = some c
  dest : m.regs.get? .x12 = some (slot g 128)
  link : m.regs.get? .x1 = some target
  returnPC : target = spot g 44 ∨ target = spot g 116
  region : (Baseline.Region.mk p (g.word m c).toNat).Valid
  count : (Baseline.Region.mk c 8).Valid
  apart : (Baseline.Region.mk p (g.word m c).toNat).Disjoint ⟨slot g 128,16⟩
  separate : (Baseline.Region.mk c 8).Disjoint ⟨slot g 128,16⟩
  aligned : p.toNat % 8 = 0
  alignedC : c.toNat % 8 = 0
  size : c = g.count ∨ c = slot g 120
  inputOK : ∀ i < min (g.word m c).toNat 8, readable g (relativeAddress p i) 1

theorem admitCall (h : Grants g) (f : Safe g m) (a : Args g m p c target) :
    ∃ mode, Entry (context g m p c target mode) := by
  obtain ⟨mode,modeGrant⟩ := h.mode _ f.toFrame
  have ok : readable g c 8 := by
    rcases a.size with eq|eq
    · exact .inl ⟨eq,rfl⟩
    · exact .inr (.inr (.inl ⟨rfl,15,by decide,eq⟩))
  have cap := h.read _ f.toFrame c 8 ok
  have input := fun i hi => h.read _ f.toFrame _ _ (a.inputOK i hi)
  refine ⟨mode,h.leafRAM _ f.toFrame,h.leafWord _ f.toFrame,?_,fun i hi => scope _ 1 (a.inputOK i hi) (by intro e; contradiction),
    scope _ 8 ok (fun _ => a.size),a.pc,a.input,a.cap,a.dest,a.link,f.sp,h.leafEven,?_,h.aligned,
    a.aligned,a.alignedC,h.align (i := 16) (by decide),a.region,a.count,?_,h.codeRegion,h.resultRegion,
    a.apart,a.separate,h.codeApart,?_,?_,?_,?_,?_,?_,h.mp,modeGrant,fun i hi => (input i hi).2,
    cap.2,fun i hi => (input i hi).1,cap.1,h.word _ f.toFrame _ (.inl ⟨16,by decide,rfl⟩),?_,
    h.leafCode _ f.toFrame⟩
  · intro i hi
    have lt : i ≤ 58 := by
      have small : Quic.Vget.RISCV64.sites.all (fun x => decide (x ≤ 58)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp small i hi)
    refine ⟨.inl ⟨rfl,.inl rfl,i,by omega,rfl⟩,.inl ⟨rfl,.inr rfl,i,by omega,rfl⟩,
      .inl ⟨rfl,.inr rfl,i+2,by omega,along _ _ 2⟩⟩
  · change Sail.BitVec.access target 0 = 0#1
    rcases a.returnPC with e|e
    · rw [e]; exact h.even 22 (by decide)
    · rw [e]; exact h.even 58 (by decide)
  · change (slot g 128).toNat + 16 ≤ 2^64
    rw [h.slotNat (by decide)]
    have := h.stackBound
    omega
  · intro i hi un
    exact un i hi (congrArg BitVec.toNat (h.resultLinear i hi).symm)
  · exact (f.regs _ (by decide)).trans h.misa
  · exact (f.regs _ (by decide)).trans h.supervisor
  · exact (f.regs _ (by decide)).trans h.machine
  · exact (f.regs _ (by decide)).trans h.privilege
  · exact (f.regs _ (by decide)).trans h.statusReg
  · change OrdinaryWordWrite m (relativeAddress (relativeAddress g.fp 128) 8)
      (relativeAddress (g.phys (slot g 128)) 8)
    rw [along,← h.resultLinear 8 (by decide)]
    exact h.word _ f.toFrame _ (.inl ⟨17,by decide,rfl⟩)

theorem subset (h : Grants g) {a : Baseline.Region}
    (d : a.Disjoint (Registered.frame .linuxRV g.key)) : a.Disjoint ⟨slot g 128,16⟩ := by
  intro b ha hb
  apply d b ha
  change g.fp.toNat ≤ b.toNat ∧ b.toNat < g.fp.toNat+160
  change (slot g 128).toNat ≤ b.toNat ∧ b.toNat < (slot g 128).toNat+16 at hb
  rw [h.slotNat (by decide)] at hb
  omega

theorem first (h : Grants g) (f : Safe g m) (pc : m.regs.get? .PC = some g.leaf)
    (src : m.regs.get? .x10 = some g.wire) (len : m.regs.get? .x11 = some g.count)
    (dest : m.regs.get? .x12 = some (slot g 128)) (link : m.regs.get? .x1 = some (spot g 44)) :
    Args g m g.wire g.count (spot g 44) := by
  obtain ⟨vr,ar,dr,_⟩ := h.owned.inputs ⟨g.wire,g.n.toNat⟩ (.tail _ (.head _))
  obtain ⟨vc,ac,dc,_⟩ := h.owned.inputs ⟨g.count,8⟩ (.head _)
  refine ⟨pc,src,len,dest,link,.inl rfl,?_,vc,?_,subset h dc,ar,ac,.inl rfl,?_⟩
  · rw [f.count h]; exact vr
  · rw [f.count h]; exact subset h dr
  · rw [f.count h]
    exact fun i hi => .inr (.inl ⟨rfl,i,by omega,rfl⟩)

theorem second (h : Grants g) (pc : m.regs.get? .PC = some g.leaf)
    (src : m.regs.get? .x10 = some (slot g 112)) (len : m.regs.get? .x11 = some (slot g 120))
    (dest : m.regs.get? .x12 = some (slot g 128)) (link : m.regs.get? .x1 = some (spot g 116))
    (size : (g.word m (slot g 120)).toNat ≤ 8) :
    Args g m (slot g 112) (slot g 120) (spot g 116) := by
  refine ⟨pc,src,len,dest,link,.inr rfl,?_,?_,?_,?_,h.align (i := 14) (by decide),
    h.align (i := 15) (by decide),.inr rfl,?_⟩
  · change (slot g 112).toNat + (g.word m (slot g 120)).toNat ≤ 2^64
    rw [h.slotNat (by decide)]
    have := h.stackBound
    omega
  · change (slot g 120).toNat + 8 ≤ 2^64
    rw [h.slotNat (by decide)]
    have := h.stackBound
    omega
  · intro b hb ht
    simp only [Baseline.Region.Contains,h.slotNat (i := 112) (by decide),h.slotNat (i := 128) (by decide)] at hb ht
    omega
  · intro b hb ht
    simp only [Baseline.Region.Contains,h.slotNat (i := 120) (by decide),h.slotNat (i := 128) (by decide)] at hb ht
    omega
  · intro i hi
    exact .inr (.inr (.inr ⟨rfl,i,by omega,along _ _ _⟩))

end Leaf

end Quic.V2.RISCV64
