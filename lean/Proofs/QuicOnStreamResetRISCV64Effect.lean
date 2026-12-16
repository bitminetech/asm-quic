import Proofs.QuicOnStreamResetRISCV64Admit

noncomputable section
namespace Quic.OnStreamReset.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

open Quic.Lookup.RVBody (scratch viewEq)
open Quic.CloseTimer.RISCV64 (wordRegs)
variable (c : Call)

abbrev Back (t : RAMMachine) (es : List Obs) := Ran c (child c) t es

theorem lookupKept {k} (a : Lookup.RVBody.Call k)
    (w : Lookup.Witness (Lookup.RVBody.model k) a t es) : Lookup.RVBody.Kept a t := by
  obtain ⟨v,xs,h⟩ := Lookup.RVBody.invoke (Lookup.RVBody.admit a (Lookup.RVBody.launched a))
  obtain ⟨p,abi⟩ := Lookup.RVBody.exitRun a h
  have ret : Lookup.Returned (Lookup.RVBody.model k) a (Lookup.RVBody.finish a v) :=
    ⟨((((Lookup.RVBody.setupRun a).1).append h.path).append p).first,abi.1⟩
  have eq : t = Lookup.RVBody.finish a v := First.unique w.first ret
  rw [eq]
  have kept := (Lookup.RVBody.afterCall a h).1
  exact ⟨fun r no _ _ => abi.2 r no,kept.footprint,kept.outside,kept.retains⟩

theorem after (h : Back c t es) : Kept c t := by
  have pre := (setupRun c).2
  have k := lookupKept (child c) h.run
  refine ⟨fun r no x y => (k.regs r (by simp [StreamResetLocal.RISCV64.LocalScratch,ScratchRegister,scratch] at no ⊢;grind) x y).trans (pre.regs r no x y),
    fun i hi => (pre.footprint i hi).trans (k.footprint i (.inl hi)),?_,pre.retains.trans k.retains⟩
  intro i out
  refine (k.outside i ?_).trans (pre.outside i out)
  rintro v (mem|mem)
  · exact out _ (.inl (c.grants.loans.outputIn.sub mem))
  · exact out _ (.inl (c.grants.loans.privateIn.sub mem))

theorem spAfter (h : Back c t es) : t.regs.get? .x2 = some c.g.d.base := by
  have abi : Lookup.RVBody.ABI (child c) t := h.run.abi
  exact (abi.2 .x2 (by simp [scratch])).trans (admit c).sp

theorem resultWord (h : Back c t es) :
    mappedBytes (mapping c.g t) c.g.d.base 8 = c.g.d.d.v.answer := by
  refine Eq.trans ?_ (mappedWrite c t c.g.d.base c.g.d.d.v.answer (low c).1)
  apply viewEq
  intro i hi
  have b : t.mem[(c.g.physical (atByte c.g.d.d.b.output i)).toNat]? =
      some (((child c).g.d.v.answer >>> (8 * i)).setWidth 8) := h.run.result.2 i hi
  rw [outputEq,← h.same.2.2.answer] at b
  have p := patchWord_byte t (c.g.physical c.g.d.base) c.g.d.d.v.answer i hi
  simp only [mapping,resident,Lookup.RVBody.mapping,mappedRead,b]
  rw [c.grants.writeLinear _ (low c).1 i hi]
  exact congrArg (fun w => Option.getD w 0) p.symm

theorem savedWord (h : Back c t es) {i : Nat} (pos : i = 8 ∨ i = 24 ∨ i = 16) :
    mappedBytes (mapping c.g t) (atByte c.g.d.base i) 8 =
    mappedBytes (mapping c.g (launch c)) (atByte c.g.d.base i) 8 := by
  apply viewEq
  intro j hj
  have f : Lookup.RVBody.Frame (child c) t := h.run.frame
  apply congrArg (fun w => Option.getD w 0)
  apply f
  intro v hv eq
  have ok := (stack c (.inr pos)).1
  have same := c.grants.writeInjective _ ok v j hj (BitVec.eq_of_toNat_eq eq)
  apply c.grants.loans.untouched (i := i) (j := j) (k := 0) (by simpa [atByte] using outputEq c)
    (by decide) (by change i+j < 32;omega) (by omega) hj
  rw [same];exact hv

theorem savedLink (h : Back c t es) :
    mappedBytes (mapping c.g t) (c.g.d.base+24) 8 = c.g.d.ret := by
  let q := phase c (stateArg c) 12
  refine (savedWord c h (.inr (.inl rfl))).trans ?_
  refine (mappedOther c q (c.g.d.base+8) (c.g.d.base+24) c.g.d.d.b.state (high c).1 ?_).trans ?_
  · intro i hi j hj bad
    unfold atByte at bad
    have eq : 8#64 + BitVec.ofNat 64 i = 24#64 + BitVec.ofNat 64 j := by bv_omega
    have val := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat,BitVec.toNat_add] at val
    omega
  · refine (mappedOther c (phase c (saved c) 6) (c.g.d.base+16) (c.g.d.base+24) c.g.d.event
      (middle c).1 ?_).trans (mappedWrite c (phase c (start c) 4) (c.g.d.base+24) c.g.d.ret (top c).1)
    intro i hi j hj bad
    unfold atByte at bad
    have eq : 16#64 + BitVec.ofNat 64 i = 24#64 + BitVec.ofNat 64 j := by bv_omega
    have val := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat,BitVec.toNat_add] at val
    omega

theorem savedEvent (h : Back c t es) :
    mappedBytes (mapping c.g t) (c.g.d.base+16) 8 = c.g.d.event := by
  let q := phase c (stateArg c) 12
  refine (savedWord c h (.inr (.inr rfl))).trans ?_
  refine (mappedOther c q (c.g.d.base+8) (c.g.d.base+16) c.g.d.d.b.state (high c).1 ?_).trans ?_
  · intro i hi j hj bad
    unfold atByte at bad
    have eq : 8#64 + BitVec.ofNat 64 i = 16#64 + BitVec.ofNat 64 j := by bv_omega
    have val := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat,BitVec.toNat_add] at val
    omega
  · exact mappedWrite c (phase c (saved c) 6) (c.g.d.base+16) c.g.d.event (middle c).1

theorem savedState (h : Back c t es) :
    mappedBytes (mapping c.g t) (c.g.d.base+8) 8 = c.g.d.d.b.state :=
  (savedWord c h (.inl rfl)).trans (mappedWrite c (phase c (stateArg c) 12)
    (c.g.d.base+8) c.g.d.d.b.state (high c).1)

end Quic.OnStreamReset.RVBody
