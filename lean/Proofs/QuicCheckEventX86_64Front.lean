import Proofs.QuicCheckEventX86_64Header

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
theorem checkRoom (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .room
      (if 16 ≤ c.d.a.count then (.test .size) else (.last .bad)) := by
  intro s h
  let t := set s .rcx (num c.d.a.count) (atByte c.d.a.entry 7)
  have left := read4 h.toLive h.pc
  have g : Live c t := h.toLive.setReg .rcx (by simp) (num c.d.a.count) _
  have ptr : t.rip = atByte c.d.a.entry 7 := by
    rfl
  have val : t.regs.rcx = (num c.d.a.count) := rfl
  have cap : (num c.d.a.count).toNat = c.d.a.count := Nat.mod_eq_of_lt c.d.cap
  have right := cmp7 g ptr val
  rw [cap] at right
  have live := g.checkedAt (num c.d.a.count) 16 (atByte c.d.a.entry (if 16 ≤ c.d.a.count then 17 else 234))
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
  let t := set s .r8 (field c 0) (atByte c.d.a.entry 20)
  have left := read17 h.toLive h.pc (by omega)
  have g : Live c t := h.toLive.setReg .r8 (by simp) (field c 0) _
  have ptr : t.rip = atByte c.d.a.entry 20 := by
    rfl
  have val : t.regs.r8 = (field c 0) := rfl
  have right := cmp20 g ptr val
  have live := g.checkedAt (field c 0) 16 (atByte c.d.a.entry (if 16 ≤ (field c 0).toNat then 30 else 234))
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
  let t := set s .rax (field c 8) (atByte c.d.a.entry 56)
  have left := read52 h.toLive h.pc (by omega)
  have g : Live c t := h.toLive.setReg .rax (by simp) (field c 8) _
  have ptr : t.rip = atByte c.d.a.entry 56 := by
    rfl
  have val : t.regs.rax = (field c 8) := rfl
  have right := cmp56 g ptr val
  have live := g.checkedAt (field c 8) 1 (atByte c.d.a.entry (if (field c 8).toNat = 1 then 103 else 62))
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
  let t := set s .rax (field c 64) (atByte c.d.a.entry 154)
  have left := read150 h.toLive h.pc (by omega)
  have g : Live c t := h.toLive.setReg .rax (by simp) (field c 64) _
  have ptr : t.rip = atByte c.d.a.entry 154 := by
    rfl
  have val : t.regs.rax = (field c 64) := rfl
  have right := cmp154 g ptr val
  have live := g.checkedAt (field c 64) 48 (atByte c.d.a.entry (if (field c 64).toNat ≤ 48 then 160 else 234))
  refine ⟨_,left.append right,live,?_,?_⟩
  · by_cases ok : (field c 64).toNat ≤ 48 <;> simp only [ok,if_true,if_false] <;> rfl
  · by_cases ok : (field c 64).toNat ≤ 48
    · simp only [if_pos ok];exact fit
    · simp only [if_neg ok];exact True.intro

end Quic.CheckEvent.X86_64
