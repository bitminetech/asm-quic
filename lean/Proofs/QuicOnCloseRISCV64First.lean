import Expected.QuicOnCloseRISCV64
import Proofs.QuicOnCloseUntouched
import Proofs.QuicLookupRISCV64Finish
import Proofs.QuicOnCloseRISCV64Decode

noncomputable section
namespace Quic.OnClose.RVBody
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

open Quic.Lookup.RVBody (runSome)

abbrev Until (c : Call) := Prefix (advance c.g.d) (fun s => s.regs.get? .PC = some c.g.d.ret ∨
  s.regs.get? .PC = some c.g.d.close.base)

theorem childStep (h : Lookup.RVBody.advance .connection c.g.d.d.b s = some t) :
    ¬ (s.regs.get? .PC = some c.g.d.ret ∨ s.regs.get? .PC = some c.g.d.close.base) ∧ advance c.g.d s = some t := by
  have hasPC : ∃ pc, s.regs.get? .PC = some pc := by
    cases e : s.regs.get? .PC with
    | some pc => exact ⟨pc,rfl⟩
    | none => simp [Lookup.RVBody.advance,e] at h
  obtain ⟨pc,atPC⟩ := hasPC
  have location : (c.g.d.d.b.code .linuxRV .connection).Contains pc ∨
      (c.g.d.d.b.callee .linuxRV).Contains pc := by
    simp only [Lookup.RVBody.advance,atPC,runSome] at h
    by_cases a : c.g.d.d.b.entry.toNat ≤ pc.toNat ∧
        pc.toNat < c.g.d.d.b.entry.toNat + (Lookup.Linked.image .linuxRV .connection).length
    · left
      change c.g.d.d.b.entry.toNat ≤ pc.toNat ∧ pc.toNat < c.g.d.d.b.entry.toNat + 40
      change _ ∧ pc.toNat < c.g.d.d.b.entry.toNat + 38 at a
      omega
    by_cases b : c.g.d.d.b.target.toNat ≤ pc.toNat ∧ pc.toNat < c.g.d.d.b.target.toNat+64
    · exact .inr b
    rw [if_neg a,if_neg b] at h
    cases h
  have outside : ¬ (c.g.d.entry.toNat ≤ pc.toNat ∧ pc.toNat < c.g.d.entry.toNat+80) := by
    intro hit
    have inCode : c.g.d.code.Contains pc := by
      change c.g.d.entry.toNat ≤ pc.toNat ∧ pc.toNat < c.g.d.entry.toNat+80
      omega
    exact location.elim (c.grants.loans.separate.1 _ inCode) (c.grants.loans.separate.2 _ inCode)
  refine ⟨?_,?_⟩
  · rintro (eq | eq)
    · have ret := Option.some.inj (atPC.symm.trans eq)
      subst pc
      exact location.elim c.grants.loans.ret.2.1 c.grants.loans.ret.2.2
    · have dest := Option.some.inj (atPC.symm.trans eq)
      subst pc
      exact location.elim c.grants.loans.closePC.2.1 c.grants.loans.closePC.2.2.1
  · simp only [advance,atPC,runSome,if_neg outside,h]

theorem childPath (c : Call) (a : Child) (same : c.g.d.d.b = a.g.d.b)
    (run : Lookup.RVBody.Until a s t) : Until c s t := by
  induction run with
  | done => exact .done _
  | next _ h _ ih =>
    rw [← same] at h
    exact .next (childStep (c := c) h).1 (childStep (c := c) h).2 ih

theorem Route.first (run : Route c s es t) : Until c s t := by
  induction run with
  | done => exact .done _
  | @one s t i off pc step _ _ =>
    have bounds : (Linked.offsets .linuxRV).all (fun j => decide (j < 80)) = true := by decide +kernel
    have bound := of_decide_eq_true (List.all_eq_true.mp bounds i off)
    have valid := (c.grants.loans.text c.g.d.code (by simp [Data.texts])).1
    have size : c.g.d.code.size = 80 := rfl
    have hit := member valid (i := i) (by omega)
    let v := atByte c.g.d.entry i
    change c.g.d.code.Contains v at hit
    have inBody : c.g.d.entry.toNat ≤ v.toNat ∧ v.toNat < c.g.d.entry.toNat + 80 := by
      change c.g.d.entry.toNat + 80 ≤ 2^64 at valid
      unfold v
      rw [disp (by omega)]
      omega
    change s.regs.get? .PC = some v at pc
    refine .next (fun test => test.elim
      (fun eq => c.grants.loans.ret.1 ((Option.some.inj (pc.symm.trans eq)) ▸ hit))
      (fun eq => c.grants.loans.closePC.1 ((Option.some.inj (pc.symm.trans eq)) ▸ hit))) ?_ (.done _)
    simp only [advance,pc,runSome,if_pos inBody,step]
  | @connection child es t same _ run => exact childPath c child same.1 run.first.1
  | append _ _ left right => exact left.trans right

theorem Route.cons {e : Obs} {xs} (a : Route c s [e] t) (b : Route c t xs u) :
    Route c s (e :: xs) u := .append a b

structure Ran (c : Call) (a : Child) (t : RAMMachine) (es : List Obs) : Prop where
  run : Lookup.Witness lookup a t es
  path : Route c a.g.s es t
  nested : Nested lookup c.g.d es
  same : Lookup.Public c.g.d.d a.g.d

theorem invoke (a : Child) (same : Lookup.Public c.g.d.d a.g.d) (edge : c.g.d.d.l = a.g.d.l) :
    ∃ t es, Ran c a t es := by
  obtain ⟨t,es,w⟩ := Lookup.RVBody.total .connection a
  exact ⟨t,es,w,.connection same edge w,⟨a,t,same,edge,w⟩,same⟩

end Quic.OnClose.RVBody
