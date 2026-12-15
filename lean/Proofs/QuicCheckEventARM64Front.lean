import Proofs.QuicCheckEventARM64Header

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
theorem checkRoom (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .room
      (if 16 ≤ c.d.a.count then (.test .size) else (.last .bad)) := by
  intro s h
  let t := set s 3 (num c.d.a.count)
  have left := read8 h.toLive h.pc
  have g : Live c t := h.toLive.setReg (r := 3) (by decide) (by decide) (num c.d.a.count)
  have ptr : t.pc = atByte c.d.a.entry 12 := by
    have p : s.pc = atByte c.d.a.entry 8 := h.pc
    change s.pc+4 = _;rw [p,atByte,BitVec.add_assoc];rfl
  have val : reg t 3 = (num c.d.a.count) := rfl
  have cap : (num c.d.a.count).toNat = c.d.a.count := Nat.mod_eq_of_lt c.d.cap
  have right := cmp12 g ptr val
  rw [cap] at right
  have live := g.checkedAt (num c.d.a.count) 16 (atByte c.d.a.entry (if 16 ≤ c.d.a.count then 20 else 280))
  refine ⟨_,left.append right,live,?_,?_⟩
  · by_cases ok : 16 ≤ c.d.a.count <;> simp only [ok,if_true,if_false] <;> rfl
  · by_cases ok : 16 ≤ c.d.a.count
    · simp only [if_pos ok];exact ⟨ok,rfl⟩
    · simp only [if_neg ok];exact True.intro

theorem checkSize (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .size
      (if 16 ≤ (field c 0).toNat then (.test .aligned) else (.last .bad)) := by
  intro s h
  obtain ⟨fit,avail⟩ := h.fact
  let t := set s 4 (field c 0)
  have left := read20 h.toLive h.pc (by omega)
  have g : Live c t := h.toLive.setReg (r := 4) (by decide) (by decide) (field c 0)
  have ptr : t.pc = atByte c.d.a.entry 24 := by
    have p : s.pc = atByte c.d.a.entry 20 := h.pc
    change s.pc+4 = _;rw [p,atByte,BitVec.add_assoc];rfl
  have val : reg t 4 = (field c 0) := rfl
  have right := cmp24 g ptr val
  have live := g.checkedAt (field c 0) 16 (atByte c.d.a.entry (if 16 ≤ (field c 0).toNat then 32 else 280))
  refine ⟨_,left.append right,live,?_,?_⟩
  · by_cases ok : 16 ≤ (field c 0).toNat <;> simp only [ok,if_true,if_false] <;> rfl
  · by_cases ok : 16 ≤ (field c 0).toNat
    · simp only [if_pos ok];exact ⟨fit,avail,rfl⟩
    · simp only [if_neg ok];exact True.intro

theorem checkK1 (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .k1
      (if (field c 8).toNat = 1 then (.test .datagram) else (.test .k2)) := by
  intro s h
  obtain ⟨fit,bound,sz⟩ := h.fact
  let t := set s 5 (field c 8)
  have left := read48 h.toLive h.pc (by omega)
  have g : Live c t := h.toLive.setReg (r := 5) (by decide) (by decide) (field c 8)
  have ptr : t.pc = atByte c.d.a.entry 52 := by
    have p : s.pc = atByte c.d.a.entry 48 := h.pc
    change s.pc+4 = _;rw [p,atByte,BitVec.add_assoc];rfl
  have val : reg t 5 = (field c 8) := rfl
  have right := cmp52 g ptr val
  have live := g.checkedAt (field c 8) 1 (atByte c.d.a.entry (if (field c 8).toNat = 1 then 112 else 60))
  refine ⟨_,left.append right,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 1 <;> simp only [ok,if_true,if_false] <;> rfl
  · by_cases ok : (field c 8).toNat = 1
    · simp only [if_pos ok];exact ⟨bound,sz⟩
    · simp only [if_neg ok];exact ⟨bound,sz,rfl⟩

theorem checkPeer (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .peer
      (if (field c 64).toNat ≤ 48 then (.last .addr32) else (.last .bad)) := by
  intro s h
  have fit : 120 ≤ c.d.a.count := h.fact
  let t := set s 5 (field c 64)
  have left := read172 h.toLive h.pc (by omega)
  have g : Live c t := h.toLive.setReg (r := 5) (by decide) (by decide) (field c 64)
  have ptr : t.pc = atByte c.d.a.entry 176 := by
    have p : s.pc = atByte c.d.a.entry 172 := h.pc
    change s.pc+4 = _;rw [p,atByte,BitVec.add_assoc];rfl
  have val : reg t 5 = (field c 64) := rfl
  have right := cmp176 g ptr val
  have live := g.checkedAt (field c 64) 48 (atByte c.d.a.entry (if (field c 64).toNat ≤ 48 then 184 else 280))
  refine ⟨_,left.append right,live,?_,?_⟩
  · by_cases ok : (field c 64).toNat ≤ 48 <;> simp only [ok,if_true,if_false] <;> rfl
  · by_cases ok : (field c 64).toNat ≤ 48
    · simp only [if_pos ok];exact fit
    · simp only [if_neg ok];exact True.intro

end Quic.CheckEvent.ARM64
