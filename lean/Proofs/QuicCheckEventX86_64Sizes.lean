import Proofs.QuicCheckEventX86_64Arithmetic

namespace Quic.CheckEvent.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)


set_option linter.unusedSimpArgs false
theorem checkFits (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .fits
      (if (field c 0).toNat ≤ c.d.a.count then (.test .k1) else (.last .bad)) := by
  intro s h
  obtain ⟨fit,avail,sz⟩ := h.fact
  have cap : (num c.d.a.count).toNat = c.d.a.count := Nat.mod_eq_of_lt c.d.cap
  have last := cmp43 h.toLive h.pc avail sz
  rw [cap] at last
  have live := h.toLive.checkedAt (num c.d.a.count) (field c 0) (atByte c.d.a.entry (if (field c 0).toNat ≤ c.d.a.count then 52 else 234))
  refine ⟨_,last,live,?_,?_⟩
  · by_cases ok : (field c 0).toNat ≤ c.d.a.count <;> simp only [ok,if_true,if_false] <;> rfl
  · by_cases ok : (field c 0).toNat ≤ c.d.a.count
    · simp only [if_pos ok];exact ⟨fit,ok,sz⟩
    · simp only [if_neg ok];exact True.intro

theorem checkCount (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .count
      (if (field c 56).toNat < 65536 then (.test .payload) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,fit,sz⟩ := h.fact
  let q0 := set s .rax (field c 56) (atByte c.d.a.entry 113)
  have step0 := read109 h.toLive h.pc (by omega)
  have g0 : Live c q0 := h.toLive.setReg .rax (by simp) (field c 56) _
  have pc0 : q0.rip = atByte c.d.a.entry 113 := by
    rfl
  have amount : q0.regs.rax = (field c 56) := rfl
  have last := cmp113 g0 pc0 amount
  have live := g0.checkedAt (field c 56) 65536 (atByte c.d.a.entry (if (field c 56).toNat < 65536 then 121 else 234))
  refine ⟨_,step0.append (last),live,?_,?_⟩
  · by_cases ok : (field c 56).toNat < 65536 <;> simp only [ok,if_true,if_false] <;> rfl
  · by_cases ok : (field c 56).toNat < 65536
    · simp only [if_pos ok];exact ⟨bound,fit,sz,amount,ok⟩
    · simp only [if_neg ok];exact True.intro

theorem checkPayload (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .payload
      (if 64 + (field c 56).toNat ≤ (field c 0).toNat then (.last .addr24) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,fit,sz,amount,small⟩ := h.fact
  let q0 := arith121 c s (field c 56)
  have step0 := op121 h.toLive h.pc amount
  have g0 : Live c q0 := h.toLive.arith121At (field c 56)
  have pc0 : q0.rip = atByte c.d.a.entry 125 := by
    rfl
  have v : q0.regs.rax = ((field c 56)+64) := rfl
  have keep : q0.regs.r8 = (field c 0) := sz
  have sum : ((field c 56)+64).toNat = 64 + (field c 56).toNat := by
    rw [BitVec.toNat_add,show (64 : Address).toNat = 64 by rfl,Nat.mod_eq_of_lt (by omega)];omega
  have last := cmp125 g0 pc0 keep v
  rw [sum] at last
  have live := g0.checkedAt (field c 0) ((field c 56)+64) (atByte c.d.a.entry (if 64 + (field c 56).toNat ≤ (field c 0).toNat then 130 else 234))
  refine ⟨_,step0.append (last),live,?_,?_⟩
  · by_cases ok : 64 + (field c 56).toNat ≤ (field c 0).toNat <;> simp only [ok,if_true,if_false] <;> rfl
  · by_cases ok : 64 + (field c 56).toNat ≤ (field c 0).toNat
    · simp only [if_pos ok];exact show 64 ≤ c.d.a.count by omega
    · simp only [if_neg ok];exact True.intro

theorem checkLength (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .length
      (if (field c 24).toNat ≤ (field c 0).toNat - 32 then (.last .written) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,fit,sz⟩ := h.fact
  let q0 := set s .rax (field c 24) (atByte c.d.a.entry 192)
  have step0 := read188 h.toLive h.pc (by omega)
  have g0 : Live c q0 := h.toLive.setReg .rax (by simp) (field c 24) _
  have pc0 : q0.rip = atByte c.d.a.entry 192 := by
    rfl
  have keep : q0.regs.r8 = (field c 0) := sz
  let q1 := arith192 c q0 (field c 0)
  have step1 := op192 g0 pc0 keep
  have g1 : Live c q1 := g0.arith192At (field c 0)
  have pc1 : q1.rip = atByte c.d.a.entry 196 := by
    rfl
  have remain : q1.regs.r8 = ((field c 0)-32) := rfl
  have amount : q1.regs.rax = (field c 24) := rfl
  have sub : ((field c 0)-32).toNat = (field c 0).toNat - 32 := by
    rw [BitVec.toNat_sub,show (32 : Address).toNat = 32 by rfl];omega
  have last := cmp196 g1 pc1 remain amount
  rw [sub] at last
  have live := g1.checkedAt ((field c 0)-32) (field c 24) (atByte c.d.a.entry (if (field c 24).toNat ≤ (field c 0).toNat - 32 then 201 else 234))
  refine ⟨_,step0.append (step1.append (last)),live,?_,?_⟩
  · by_cases ok : (field c 24).toNat ≤ (field c 0).toNat - 32 <;> simp only [ok,if_true,if_false] <;> rfl
  · by_cases ok : (field c 24).toNat ≤ (field c 0).toNat - 32
    · simp only [if_pos ok];exact True.intro
    · simp only [if_neg ok];exact True.intro

end Quic.CheckEvent.X86_64
