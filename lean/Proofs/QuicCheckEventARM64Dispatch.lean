import Proofs.QuicCheckEventARM64Kind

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
theorem checkK2 (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .k2
      (if (field c 8).toNat = 2 then (.test .dial) else (.test .k3)) := by
  intro s h
  obtain ⟨bound,sz,tag⟩ := h.fact
  unfold reg at sz tag
  have path := cmp60 h.toLive h.pc tag
  have live := h.toLive.checkedAt (field c 8) 2 (atByte c.d.a.entry (if (field c 8).toNat = 2 then 164 else 68))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 2 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 8).toNat = 2
    · simp only [if_pos ok]; exact ⟨bound,sz⟩
    · simp only [if_neg ok]; exact ⟨bound,sz,tag⟩

theorem checkK3 (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .k3
      (if (field c 8).toNat = 3 then (.test .openSize) else (.test .k4)) := by
  intro s h
  obtain ⟨bound,sz,tag⟩ := h.fact
  unfold reg at sz tag
  have path := cmp68 h.toLive h.pc tag
  have live := h.toLive.checkedAt (field c 8) 3 (atByte c.d.a.entry (if (field c 8).toNat = 3 then 200 else 76))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 3 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 8).toNat = 3
    · simp only [if_pos ok]; exact ⟨bound,sz⟩
    · simp only [if_neg ok]; exact ⟨bound,sz,tag⟩

theorem checkK4 (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .k4
      (if (field c 8).toNat = 4 then (.test .write) else (.test .k5)) := by
  intro s h
  obtain ⟨bound,sz,tag⟩ := h.fact
  unfold reg at sz tag
  have path := cmp76 h.toLive h.pc tag
  have live := h.toLive.checkedAt (field c 8) 4 (atByte c.d.a.entry (if (field c 8).toNat = 4 then 212 else 84))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 4 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 8).toNat = 4
    · simp only [if_pos ok]; exact ⟨bound,sz⟩
    · simp only [if_neg ok]; exact ⟨bound,sz,tag⟩

theorem checkK5 (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .k5
      (if (field c 8).toNat = 5 then (.test .closeSize) else (.test .k6)) := by
  intro s h
  obtain ⟨bound,sz,tag⟩ := h.fact
  unfold reg at sz tag
  have path := cmp84 h.toLive h.pc tag
  have live := h.toLive.checkedAt (field c 8) 5 (atByte c.d.a.entry (if (field c 8).toNat = 5 then 240 else 92))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 5 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 8).toNat = 5
    · simp only [if_pos ok]; exact ⟨bound,sz⟩
    · simp only [if_neg ok]; exact ⟨bound,sz,tag⟩

theorem checkK6 (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .k6
      (if (field c 8).toNat = 6 then (.test .code) else (.test .k7)) := by
  intro s h
  obtain ⟨bound,sz,tag⟩ := h.fact
  unfold reg at sz tag
  have path := cmp92 h.toLive h.pc tag
  have live := h.toLive.checkedAt (field c 8) 6 (atByte c.d.a.entry (if (field c 8).toNat = 6 then 252 else 100))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 6 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 8).toNat = 6
    · simp only [if_pos ok]; exact ⟨bound,sz⟩
    · simp only [if_neg ok]; exact ⟨bound,sz,tag⟩

theorem checkK7 (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .k7
      (if (field c 8).toNat = 7 then (.test .code) else (.last .unknown)) := by
  intro s h
  obtain ⟨bound,sz,tag⟩ := h.fact
  unfold reg at sz tag
  have path := cmp100 h.toLive h.pc tag
  have live := h.toLive.checkedAt (field c 8) 7 (atByte c.d.a.entry (if (field c 8).toNat = 7 then 252 else 108))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 7 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 8).toNat = 7
    · simp only [if_pos ok]; exact ⟨bound,sz⟩
    · simp only [if_neg ok]; exact True.intro

theorem checkDatagram (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .datagram
      (if 64 ≤ (field c 0).toNat then (.test .count) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,sz⟩ := h.fact
  unfold reg at sz
  have path := cmp112 h.toLive h.pc sz
  have live := h.toLive.checkedAt (field c 0) 64 (atByte c.d.a.entry (if 64 ≤ (field c 0).toNat then 120 else 280))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : 64 ≤ (field c 0).toNat <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : 64 ≤ (field c 0).toNat
    · simp only [if_pos ok]; exact ⟨bound,ok,sz⟩
    · simp only [if_neg ok]; exact True.intro

theorem checkDial (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .dial
      (if (field c 0).toNat = 120 then (.test .peer) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,sz⟩ := h.fact
  unfold reg at sz
  have path := cmp164 h.toLive h.pc sz
  have live := h.toLive.checkedAt (field c 0) 120 (atByte c.d.a.entry (if (field c 0).toNat = 120 then 172 else 280))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 0).toNat = 120 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 0).toNat = 120
    · simp only [if_pos ok]; exact by simp only [Fact]; omega
    · simp only [if_neg ok]; exact True.intro

theorem checkOpenSize (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .openSize
      (if (field c 0).toNat = 32 then (.last .opened) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,sz⟩ := h.fact
  unfold reg at sz
  have path := cmp200 h.toLive h.pc sz
  have live := h.toLive.checkedAt (field c 0) 32 (atByte c.d.a.entry (if (field c 0).toNat = 32 then 208 else 280))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 0).toNat = 32 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 0).toNat = 32
    · simp only [if_pos ok]; exact True.intro
    · simp only [if_neg ok]; exact True.intro

theorem checkWrite (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .write
      (if 32 ≤ (field c 0).toNat then (.test .length) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,sz⟩ := h.fact
  unfold reg at sz
  have path := cmp212 h.toLive h.pc sz
  have live := h.toLive.checkedAt (field c 0) 32 (atByte c.d.a.entry (if 32 ≤ (field c 0).toNat then 220 else 280))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : 32 ≤ (field c 0).toNat <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : 32 ≤ (field c 0).toNat
    · simp only [if_pos ok]; exact ⟨bound,ok,sz⟩
    · simp only [if_neg ok]; exact True.intro

theorem checkCloseSize (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .closeSize
      (if (field c 0).toNat = 24 then (.last .closed) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,sz⟩ := h.fact
  unfold reg at sz
  have path := cmp240 h.toLive h.pc sz
  have live := h.toLive.checkedAt (field c 0) 24 (atByte c.d.a.entry (if (field c 0).toNat = 24 then 248 else 280))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 0).toNat = 24 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 0).toNat = 24
    · simp only [if_pos ok]; exact True.intro
    · simp only [if_neg ok]; exact True.intro

theorem checkCode (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .code
      (if (field c 0).toNat = 32 then (.test .badCode) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,sz⟩ := h.fact
  unfold reg at sz
  have path := cmp252 h.toLive h.pc sz
  have live := h.toLive.checkedAt (field c 0) 32 (atByte c.d.a.entry (if (field c 0).toNat = 32 then 260 else 280))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 0).toNat = 32 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 0).toNat = 32
    · simp only [if_pos ok]; exact by simp only [Fact]; omega
    · simp only [if_neg ok]; exact True.intro

end Quic.CheckEvent.ARM64
