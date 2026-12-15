import Proofs.QuicCheckEventARM64Arithmetic

namespace Quic.CheckEvent.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (header reg)


set_option linter.unusedSimpArgs false
theorem checkFits (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .fits
      (if (field c 0).toNat ≤ c.d.a.count then (.test .k1) else (.last .bad)) := by
  intro s h
  obtain ⟨fit,avail,sz⟩ := h.fact
  have cap : (num c.d.a.count).toNat = c.d.a.count := Nat.mod_eq_of_lt c.d.cap
  have last := cmp40 h.toLive h.pc sz avail
  rw [cap] at last
  have live := h.toLive.checkedAt (field c 0) (num c.d.a.count) (atByte c.d.a.entry (if (field c 0).toNat ≤ c.d.a.count then 48 else 280))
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
  let q0 := set s 5 (field c 56)
  have step0 := read120 h.toLive h.pc (by omega)
  have g0 : Live c q0 := h.toLive.setReg (r := 5) (by decide) (by decide) (field c 56)
  have pc0 : q0.pc = atByte c.d.a.entry 124 := by
    have prev : s.pc = atByte c.d.a.entry 120 := h.pc
    change s.pc+4 = _;rw [prev,atByte,BitVec.add_assoc];rfl
  let q1 := set q0 6 65536
  have step1 := op124 g0 pc0
  have g1 : Live c q1 := g0.setReg (r := 6) (by decide) (by decide) 65536
  have pc1 : q1.pc = atByte c.d.a.entry 128 := by
    have prev : q0.pc = atByte c.d.a.entry 124 := pc0
    change q0.pc+4 = _;rw [prev,atByte,BitVec.add_assoc];rfl
  have amount : reg q1 5 = (field c 56) := rfl
  have cap : reg q1 6 = 65536 := rfl
  have last := cmp128 g1 pc1 amount cap
  rw [show (65536 : Address).toNat = 65536 by rfl] at last
  have live := g1.checkedAt (field c 56) 65536 (atByte c.d.a.entry (if (field c 56).toNat < 65536 then 136 else 280))
  refine ⟨_,step0.append (step1.append (last)),live,?_,?_⟩
  · by_cases ok : (field c 56).toNat < 65536 <;> simp only [ok,if_true,if_false] <;> rfl
  · by_cases ok : (field c 56).toNat < 65536
    · simp only [if_pos ok];exact ⟨bound,fit,sz,amount,ok⟩
    · simp only [if_neg ok];exact True.intro

theorem checkPayload (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .payload
      (if 64 + (field c 56).toNat ≤ (field c 0).toNat then (.last .addr24) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,fit,sz,amount,small⟩ := h.fact
  let q0 := set s 5 ((field c 56)+64)
  have step0 := op136 h.toLive h.pc amount
  have g0 : Live c q0 := h.toLive.setReg (r := 5) (by decide) (by decide) ((field c 56)+64)
  have pc0 : q0.pc = atByte c.d.a.entry 140 := by
    have prev : s.pc = atByte c.d.a.entry 136 := h.pc
    change s.pc+4 = _;rw [prev,atByte,BitVec.add_assoc];rfl
  have v : reg q0 5 = ((field c 56)+64) := rfl
  have keep : reg q0 4 = (field c 0) := sz
  have sum : ((field c 56)+64).toNat = 64 + (field c 56).toNat := by
    rw [BitVec.toNat_add,show (64 : Address).toNat = 64 by rfl,Nat.mod_eq_of_lt (by omega)];omega
  have last := cmp140 g0 pc0 v keep
  rw [sum] at last
  have live := g0.checkedAt ((field c 56)+64) (field c 0) (atByte c.d.a.entry (if 64 + (field c 56).toNat ≤ (field c 0).toNat then 148 else 280))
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
  let q0 := set s 5 (field c 24)
  have step0 := read220 h.toLive h.pc (by omega)
  have g0 : Live c q0 := h.toLive.setReg (r := 5) (by decide) (by decide) (field c 24)
  have pc0 : q0.pc = atByte c.d.a.entry 224 := by
    have prev : s.pc = atByte c.d.a.entry 220 := h.pc
    change s.pc+4 = _;rw [prev,atByte,BitVec.add_assoc];rfl
  have keep : reg q0 4 = (field c 0) := sz
  let q1 := set q0 6 ((field c 0)-32)
  have step1 := op224 g0 pc0 keep
  have g1 : Live c q1 := g0.setReg (r := 6) (by decide) (by decide) ((field c 0)-32)
  have pc1 : q1.pc = atByte c.d.a.entry 228 := by
    have prev : q0.pc = atByte c.d.a.entry 224 := pc0
    change q0.pc+4 = _;rw [prev,atByte,BitVec.add_assoc];rfl
  have remain : reg q1 6 = ((field c 0)-32) := rfl
  have amount : reg q1 5 = (field c 24) := rfl
  have sub : ((field c 0)-32).toNat = (field c 0).toNat - 32 := by
    rw [BitVec.toNat_sub,show (32 : Address).toNat = 32 by rfl];omega
  have last := cmp228 g1 pc1 amount remain
  rw [sub] at last
  have live := g1.checkedAt (field c 24) ((field c 0)-32) (atByte c.d.a.entry (if (field c 24).toNat ≤ (field c 0).toNat - 32 then 236 else 280))
  refine ⟨_,step0.append (step1.append (last)),live,?_,?_⟩
  · by_cases ok : (field c 24).toNat ≤ (field c 0).toNat - 32 <;> simp only [ok,if_true,if_false] <;> rfl
  · by_cases ok : (field c 24).toNat ≤ (field c 0).toNat - 32
    · simp only [if_pos ok];exact True.intro
    · simp only [if_neg ok];exact True.intro

end Quic.CheckEvent.ARM64
