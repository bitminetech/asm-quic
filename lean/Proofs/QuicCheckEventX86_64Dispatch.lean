import Proofs.QuicCheckEventX86_64Kind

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
theorem checkK2 (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .k2
      (if (field c 8).toNat = 2 then (.test .dial) else (.test .k3)) := by
  intro s h
  obtain ⟨bound,sz,tag⟩ := h.fact
  have path := cmp62 h.toLive h.pc tag
  have live := h.toLive.checkedAt (field c 8) 2 (atByte c.d.a.entry (if (field c 8).toNat = 2 then 144 else 68))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 2 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 8).toNat = 2 <;>
      simp [ok,Fact,tested,sz,tag,bound] <;> omega

theorem checkK3 (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .k3
      (if (field c 8).toNat = 3 then (.test .openSize) else (.test .k4)) := by
  intro s h
  obtain ⟨bound,sz,tag⟩ := h.fact
  have path := cmp68 h.toLive h.pc tag
  have live := h.toLive.checkedAt (field c 8) 3 (atByte c.d.a.entry (if (field c 8).toNat = 3 then 174 else 74))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 3 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 8).toNat = 3 <;>
      simp [ok,Fact,tested,sz,tag,bound] <;> omega

theorem checkK4 (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .k4
      (if (field c 8).toNat = 4 then (.test .write) else (.test .k5)) := by
  intro s h
  obtain ⟨bound,sz,tag⟩ := h.fact
  have path := cmp74 h.toLive h.pc tag
  have live := h.toLive.checkedAt (field c 8) 4 (atByte c.d.a.entry (if (field c 8).toNat = 4 then 182 else 80))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 4 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 8).toNat = 4 <;>
      simp [ok,Fact,tested,sz,tag,bound] <;> omega

theorem checkK5 (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .k5
      (if (field c 8).toNat = 5 then (.test .closeSize) else (.test .k6)) := by
  intro s h
  obtain ⟨bound,sz,tag⟩ := h.fact
  have path := cmp80 h.toLive h.pc tag
  have live := h.toLive.checkedAt (field c 8) 5 (atByte c.d.a.entry (if (field c 8).toNat = 5 then 203 else 86))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 5 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 8).toNat = 5 <;>
      simp [ok,Fact,tested,sz,tag,bound] <;> omega

theorem checkK6 (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .k6
      (if (field c 8).toNat = 6 then (.test .code) else (.test .k7)) := by
  intro s h
  obtain ⟨bound,sz,tag⟩ := h.fact
  have path := cmp86 h.toLive h.pc tag
  have live := h.toLive.checkedAt (field c 8) 6 (atByte c.d.a.entry (if (field c 8).toNat = 6 then 211 else 92))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 6 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 8).toNat = 6 <;>
      simp [ok,Fact,tested,sz,tag,bound] <;> omega

theorem checkK7 (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .k7
      (if (field c 8).toNat = 7 then (.test .code) else (.last .unknown)) := by
  intro s h
  obtain ⟨bound,sz,tag⟩ := h.fact
  have path := cmp92 h.toLive h.pc tag
  have live := h.toLive.checkedAt (field c 8) 7 (atByte c.d.a.entry (if (field c 8).toNat = 7 then 211 else 98))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 7 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 8).toNat = 7 <;>
      simp [ok,Fact,tested,sz,tag,bound] <;> omega

theorem checkDatagram (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .datagram
      (if 64 ≤ (field c 0).toNat then (.test .count) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,sz⟩ := h.fact
  have path := cmp103 h.toLive h.pc sz
  have live := h.toLive.checkedAt (field c 0) 64 (atByte c.d.a.entry (if 64 ≤ (field c 0).toNat then 109 else 234))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : 64 ≤ (field c 0).toNat <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : 64 ≤ (field c 0).toNat <;>
      simp [ok,Fact,tested,sz,bound] <;> omega

theorem checkDial (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .dial
      (if (field c 0).toNat = 120 then (.test .peer) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,sz⟩ := h.fact
  have path := cmp144 h.toLive h.pc sz
  have live := h.toLive.checkedAt (field c 0) 120 (atByte c.d.a.entry (if (field c 0).toNat = 120 then 150 else 234))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 0).toNat = 120 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 0).toNat = 120 <;>
      simp [ok,Fact,tested,sz,bound] <;> omega

theorem checkOpenSize (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .openSize
      (if (field c 0).toNat = 32 then (.last .opened) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,sz⟩ := h.fact
  have path := cmp174 h.toLive h.pc sz
  have live := h.toLive.checkedAt (field c 0) 32 (atByte c.d.a.entry (if (field c 0).toNat = 32 then 180 else 234))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 0).toNat = 32 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 0).toNat = 32 <;>
      simp [ok,Fact,tested,sz,bound] <;> omega

theorem checkWrite (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .write
      (if 32 ≤ (field c 0).toNat then (.test .length) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,sz⟩ := h.fact
  have path := cmp182 h.toLive h.pc sz
  have live := h.toLive.checkedAt (field c 0) 32 (atByte c.d.a.entry (if 32 ≤ (field c 0).toNat then 188 else 234))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : 32 ≤ (field c 0).toNat <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : 32 ≤ (field c 0).toNat <;>
      simp [ok,Fact,tested,sz,bound] <;> omega

theorem checkCloseSize (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .closeSize
      (if (field c 0).toNat = 24 then (.last .closed) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,sz⟩ := h.fact
  have path := cmp203 h.toLive h.pc sz
  have live := h.toLive.checkedAt (field c 0) 24 (atByte c.d.a.entry (if (field c 0).toNat = 24 then 209 else 234))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 0).toNat = 24 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 0).toNat = 24 <;>
      simp [ok,Fact,tested,sz,bound] <;> omega

theorem checkCode (c : Call os) :
    Branch (model os) c (blocks c.d.a) (At c) .code
      (if (field c 0).toNat = 32 then (.test .badCode) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,sz⟩ := h.fact
  have path := cmp211 h.toLive h.pc sz
  have live := h.toLive.checkedAt (field c 0) 32 (atByte c.d.a.entry (if (field c 0).toNat = 32 then 217 else 234))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 0).toNat = 32 <;> simp only [ok,if_pos,if_neg,if_true,if_false] <;> rfl
  · by_cases ok : (field c 0).toNat = 32 <;>
      simp [ok,Fact,tested,sz,bound] <;> omega

end Quic.CheckEvent.X86_64
