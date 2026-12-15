import Proofs.QuicCheckEventRISCV64Arithmetic

noncomputable section
namespace Quic.CheckEvent.RVBody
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


set_option linter.unusedSimpArgs false
theorem checkFits (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .fits
      (if (field c 0).toNat ≤ c.g.d.a.count then (.test .k1) else (.last .bad)) := by
  intro s h
  obtain ⟨fit,avail,sz⟩ := h.fact
  have cap : (num c.g.d.a.count).toNat = c.g.d.a.count := Nat.mod_eq_of_lt c.g.d.cap
  have last := jump30 h.toLive h.pc avail sz
  have live := h.toLive.jumpedAt 34 214 (decide ((num c.g.d.a.count).toNat < (field c 0).toNat))
  refine ⟨_,last,live,?_,?_⟩
  · by_cases ok : (field c 0).toNat ≤ c.g.d.a.count
    · have yes : ¬ ((num c.g.d.a.count).toNat < (field c 0).toNat) := by omega
      simp only [ok,if_true,jumped,decide_eq_false yes,decide_true,
        decide_false,Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : (num c.g.d.a.count).toNat < (field c 0).toNat := by omega
      simp only [ok,if_false,jumped,decide_eq_true neg,decide_false,
        decide_true,Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : (field c 0).toNat ≤ c.g.d.a.count <;>
      simp (disch := decide) [ok,jumped,Fact,write,phase,setReg,read_put,read_put_other,fit,sz]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,sz] <;> omega

theorem checkCount (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .count
      (if (field c 56).toNat < 65536 then (.test .payload) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,fit,sz⟩ := h.fact
  let q0 := write c s 94 .x5 (field c 56)
  have step0 := read90 h.toLive h.pc (by omega)
  have g0 : Live c q0 := h.toLive.writeReg 94 .x5 (field c 56) (by simp [scratch]) (by decide)
  have pc0 : q0.regs.get? .PC = some (atByte c.g.d.a.entry 94) := by
    exact read_put _ _ _
  let q1 := write c q0 96 .x6 65536
  have step1 := op94 g0 pc0
  have g1 : Live c q1 := g0.writeReg 96 .x6 65536 (by simp [scratch]) (by decide)
  have pc1 : q1.regs.get? .PC = some (atByte c.g.d.a.entry 96) := by
    exact read_put _ _ _
  have amount : q1.regs.get? .x5 = some ((field c 56)) := by
    simp (disch := decide) only [q0,q1,write,phase,setReg,read_put,read_put_other]
  have cap : q1.regs.get? .x6 = some (65536) := by
    simp (disch := decide) only [q0,q1,write,phase,setReg,read_put,read_put_other]
  have last := jump96 g1 pc1 amount cap
  have live := g1.jumpedAt 100 214 (decide ((65536 : Address).toNat ≤ (field c 56).toNat))
  refine ⟨_,step0.append (step1.append (last)),live,?_,?_⟩
  · by_cases ok : (field c 56).toNat < 65536
    · have yes : ¬ ((65536 : Address).toNat ≤ (field c 56).toNat) := by rw [show (65536 : Address).toNat = 65536 by rfl];omega
      simp only [ok,if_true,jumped,decide_eq_false yes,decide_true,
        decide_false,Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : (65536 : Address).toNat ≤ (field c 56).toNat := by rw [show (65536 : Address).toNat = 65536 by rfl];omega
      simp only [ok,if_false,jumped,decide_eq_true neg,decide_false,
        decide_true,Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : (field c 56).toNat < 65536 <;>
      simp (disch := decide) [ok,jumped,Fact,q1,q0,write,phase,setReg,read_put,read_put_other,fit,sz,bound]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,sz] <;> omega

theorem checkPayload (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .payload
      (if 64 + (field c 56).toNat ≤ (field c 0).toNat then (.last .addr24) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,fit,sz,amount,small⟩ := h.fact
  let q0 := write c s 104 .x5 ((field c 56)+64)
  have step0 := op100 h.toLive h.pc amount
  have g0 : Live c q0 := h.toLive.writeReg 104 .x5 ((field c 56)+64) (by simp [scratch]) (by decide)
  have pc0 : q0.regs.get? .PC = some (atByte c.g.d.a.entry 104) := by
    exact read_put _ _ _
  have v : q0.regs.get? .x5 = some (((field c 56)+64)) := by
    simp (disch := decide) only [q0,write,phase,setReg,read_put,read_put_other]
  have keep : q0.regs.get? .x28 = some ((field c 0)) := by
    simp (disch := decide) only [q0,write,phase,setReg,read_put,read_put_other,sz]
  have sum : ((field c 56)+64).toNat = 64 + (field c 56).toNat := by
    rw [BitVec.toNat_add,show (64 : Address).toNat = 64 by rfl,Nat.mod_eq_of_lt (by omega)];omega
  have last := jump104 g0 pc0 keep v
  have live := g0.jumpedAt 108 214 (decide ((field c 0).toNat < ((field c 56)+64).toNat))
  refine ⟨_,step0.append (last),live,?_,?_⟩
  · by_cases ok : 64 + (field c 56).toNat ≤ (field c 0).toNat
    · have yes : ¬ ((field c 0).toNat < ((field c 56)+64).toNat) := by omega
      simp only [ok,if_true,jumped,decide_eq_false yes,decide_true,
        decide_false,Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : (field c 0).toNat < ((field c 56)+64).toNat := by omega
      simp only [ok,if_false,jumped,decide_eq_true neg,decide_false,
        decide_true,Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : 64 + (field c 56).toNat ≤ (field c 0).toNat <;>
      simp (disch := decide) [ok,jumped,Fact,q0,write,phase,setReg,read_put,read_put_other,fit,sz,bound]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,sz] <;> omega

theorem checkLength (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .length
      (if (field c 24).toNat ≤ (field c 0).toNat - 32 then (.last .written) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,fit,sz,base⟩ := h.fact
  let q0 := write c s 172 .x5 (field c 24)
  have step0 := read168 h.toLive h.pc (by omega)
  have g0 : Live c q0 := h.toLive.writeReg 172 .x5 (field c 24) (by simp [scratch]) (by decide)
  have pc0 : q0.regs.get? .PC = some (atByte c.g.d.a.entry 172) := by
    exact read_put _ _ _
  have keep : q0.regs.get? .x28 = some ((field c 0)) := by
    simp (disch := decide) only [q0,write,phase,setReg,read_put,read_put_other,sz]
  have keep32 : q0.regs.get? .x6 = some (32) := by
    simp (disch := decide) only [q0,write,phase,setReg,read_put,read_put_other,base]
  let q1 := write c q0 176 .x6 ((field c 0)-32)
  have step1 := op172 g0 pc0 keep keep32
  have g1 : Live c q1 := g0.writeReg 176 .x6 ((field c 0)-32) (by simp [scratch]) (by decide)
  have pc1 : q1.regs.get? .PC = some (atByte c.g.d.a.entry 176) := by
    exact read_put _ _ _
  have remain : q1.regs.get? .x6 = some (((field c 0)-32)) := by
    simp (disch := decide) only [q0,q1,write,phase,setReg,read_put,read_put_other]
  have amount : q1.regs.get? .x5 = some ((field c 24)) := by
    simp (disch := decide) only [q0,q1,write,phase,setReg,read_put,read_put_other]
  have sub : ((field c 0)-32).toNat = (field c 0).toNat - 32 := by
    rw [BitVec.toNat_sub,show (32 : Address).toNat = 32 by rfl];omega
  have last := jump176 g1 pc1 remain amount
  have live := g1.jumpedAt 180 214 (decide (((field c 0)-32).toNat < (field c 24).toNat))
  refine ⟨_,step0.append (step1.append (last)),live,?_,?_⟩
  · by_cases ok : (field c 24).toNat ≤ (field c 0).toNat - 32
    · have yes : ¬ (((field c 0)-32).toNat < (field c 24).toNat) := by omega
      simp only [ok,if_true,jumped,decide_eq_false yes,decide_true,
        decide_false,Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : ((field c 0)-32).toNat < (field c 24).toNat := by omega
      simp only [ok,if_false,jumped,decide_eq_true neg,decide_false,
        decide_true,Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : (field c 24).toNat ≤ (field c 0).toNat - 32 <;>
      simp (disch := decide) [ok,jumped,Fact,q1,q0,write,phase,setReg,read_put,read_put_other,fit,sz,bound]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,sz] <;> omega

end Quic.CheckEvent.RVBody
