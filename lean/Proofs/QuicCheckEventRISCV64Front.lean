import Proofs.QuicCheckEventRISCV64Header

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
theorem checkRoom (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .room
      (if 16 ≤ c.g.d.a.count then (.test .size) else (.last .bad)) := by
  intro s h
  let t := write c s 8 .x7 (num c.g.d.a.count)
  have left := read4 h.toLive h.pc
  have g : Live c t := h.toLive.writeReg 8 .x7 (num c.g.d.a.count) (by simp [scratch]) (by decide)
  have ptr : t.regs.get? .PC = some (atByte c.g.d.a.entry 8) := by
    exact read_put _ _ _
  have val : t.regs.get? .x7 = some ((num c.g.d.a.count)) := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have cap : (num c.g.d.a.count).toNat = c.g.d.a.count := Nat.mod_eq_of_lt c.g.d.cap
  have right := cmp8 g ptr val
  have g1 := g.writeReg 10 .x5 16 (by simp [scratch]) (by decide)
  have g2 := g1.jumpedAt 14 214 (decide ((num c.g.d.a.count).toNat < 16))
  refine ⟨_,left.append right,g2,?_,?_⟩
  · by_cases ok : 16 ≤ c.g.d.a.count
    · have yes : ¬ ((num c.g.d.a.count).toNat < 16) := by omega
      simp only [ok,if_true,jumped,decide_eq_false yes,decide_true,
        decide_false,Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : (num c.g.d.a.count).toNat < 16 := by omega
      simp only [ok,if_false,jumped,decide_eq_true neg,decide_false,
        decide_true,Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : 16 ≤ c.g.d.a.count <;>
      simp (disch := decide) [ok,jumped,Fact,t,write,phase,setReg,read_put,read_put_other,cap]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,cap] <;> omega

theorem checkSize (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .size
      (if 16 ≤ (field c 0).toNat then (.test .aligned) else (.last .bad)) := by
  intro s h
  obtain ⟨fit,avail,sixteen⟩ := h.fact
  let t := write c s 18 .x28 (field c 0)
  have left := read14 h.toLive h.pc (by omega)
  have g : Live c t := h.toLive.writeReg 18 .x28 (field c 0) (by simp [scratch]) (by decide)
  have ptr : t.regs.get? .PC = some (atByte c.g.d.a.entry 18) := by
    exact read_put _ _ _
  have val : t.regs.get? .x28 = some ((field c 0)) := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have prev : t.regs.get? .x5 = some 16 := by
    simp (disch := decide) only [t,write,phase,setReg,read_put_other,sixteen]
  have right := jump18 g ptr val prev
  rw [show (16 : Address).toNat = 16 by rfl] at right
  have g2 := g.jumpedAt 22 214 (decide ((field c 0).toNat < 16))
  refine ⟨_,left.append right,g2,?_,?_⟩
  · by_cases ok : 16 ≤ (field c 0).toNat
    · have yes : ¬ ((field c 0).toNat < 16) := by omega
      simp only [ok,if_true,jumped,decide_eq_false yes,decide_true,
        decide_false,Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : (field c 0).toNat < 16 := by omega
      simp only [ok,if_false,jumped,decide_eq_true neg,decide_false,
        decide_true,Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : 16 ≤ (field c 0).toNat <;>
      simp (disch := decide) [ok,jumped,Fact,t,write,phase,setReg,read_put,read_put_other,fit,avail]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,fit,avail] <;> omega

theorem checkK1 (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .k1
      (if (field c 8).toNat = 1 then (.test .datagram) else (.test .k2)) := by
  intro s h
  obtain ⟨fit,bound,sz⟩ := h.fact
  let t := write c s 38 .x5 (field c 8)
  have left := read34 h.toLive h.pc (by omega)
  have g : Live c t := h.toLive.writeReg 38 .x5 (field c 8) (by simp [scratch]) (by decide)
  have ptr : t.regs.get? .PC = some (atByte c.g.d.a.entry 38) := by
    exact read_put _ _ _
  have val : t.regs.get? .x5 = some ((field c 8)) := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have right := cmp38 g ptr val
  have g1 := g.writeReg 40 .x6 1 (by simp [scratch]) (by decide)
  have g2 := g1.jumpedAt 44 82 (decide ((field c 8) = 1))
  refine ⟨_,left.append right,g2,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 1
    · have yes : (field c 8) = 1 := by bv_omega
      simp only [ok,if_true,jumped,decide_eq_true yes,decide_true,
        decide_false,Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : ¬ ((field c 8) = 1) := by bv_omega
      simp only [ok,if_false,jumped,decide_eq_false neg,decide_false,
        decide_true,Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : (field c 8).toNat = 1 <;>
      simp (disch := decide) [ok,jumped,Fact,t,write,phase,setReg,read_put,read_put_other,bound,sz]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,bound,sz] <;> omega

theorem checkPeer (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .peer
      (if (field c 64).toNat ≤ 48 then (.last .addr32) else (.last .bad)) := by
  intro s h
  have fit : 120 ≤ c.g.d.a.count := h.fact
  let t := write c s 130 .x5 (field c 64)
  have left := read126 h.toLive h.pc (by omega)
  have g : Live c t := h.toLive.writeReg 130 .x5 (field c 64) (by simp [scratch]) (by decide)
  have ptr : t.regs.get? .PC = some (atByte c.g.d.a.entry 130) := by
    exact read_put _ _ _
  have val : t.regs.get? .x5 = some ((field c 64)) := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have right := cmp130 g ptr val
  have g1 := g.writeReg 134 .x6 48 (by simp [scratch]) (by decide)
  have g2 := g1.jumpedAt 138 214 (decide (48 < (field c 64).toNat))
  refine ⟨_,left.append right,g2,?_,?_⟩
  · by_cases ok : (field c 64).toNat ≤ 48
    · have yes : ¬ (48 < (field c 64).toNat) := by omega
      simp only [ok,if_true,jumped,decide_eq_false yes,decide_true,
        decide_false,Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : 48 < (field c 64).toNat := by omega
      simp only [ok,if_false,jumped,decide_eq_true neg,decide_false,
        decide_true,Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : (field c 64).toNat ≤ 48 <;>
      simp (disch := decide) [ok,jumped,Fact,t,write,phase,setReg,read_put,read_put_other,fit]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,fit] <;> omega

end Quic.CheckEvent.RVBody
