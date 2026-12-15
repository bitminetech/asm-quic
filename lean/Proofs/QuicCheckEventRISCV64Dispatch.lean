import Proofs.QuicCheckEventRISCV64Kind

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
theorem checkK2 (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .k2
      (if (field c 8).toNat = 2 then (.test .dial) else (.test .k3)) := by
  intro s h
  obtain ⟨bound,sz,tag⟩ := h.fact
  have path := cmp44 h.toLive h.pc tag
  have mov := h.toLive.writeReg 46 .x6 2 (by simp [scratch]) (by decide)
  have live := mov.jumpedAt 50 118 (decide ((field c 8) = 2))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 2
    · have yes : (field c 8) = 2 := by bv_omega
      simp (disch := decide) only [ok,if_true,jumped,decide_eq_true yes,decide_true,decide_false,
        Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : ¬ ((field c 8) = 2) := by bv_omega
      simp (disch := decide) only [ok,if_false,jumped,decide_eq_false neg,decide_false,decide_true,
        Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : (field c 8).toNat = 2 <;>
      simp (disch := decide) [ok,jumped,Fact,write,phase,setReg,read_put,read_put_other,sz,tag,bound]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,sz,tag,bound] <;> omega

theorem checkK3 (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .k3
      (if (field c 8).toNat = 3 then (.test .openSize) else (.test .k4)) := by
  intro s h
  obtain ⟨bound,sz,tag⟩ := h.fact
  have path := cmp50 h.toLive h.pc tag
  have mov := h.toLive.writeReg 52 .x6 3 (by simp [scratch]) (by decide)
  have live := mov.jumpedAt 56 150 (decide ((field c 8) = 3))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 3
    · have yes : (field c 8) = 3 := by bv_omega
      simp (disch := decide) only [ok,if_true,jumped,decide_eq_true yes,decide_true,decide_false,
        Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : ¬ ((field c 8) = 3) := by bv_omega
      simp (disch := decide) only [ok,if_false,jumped,decide_eq_false neg,decide_false,decide_true,
        Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : (field c 8).toNat = 3 <;>
      simp (disch := decide) [ok,jumped,Fact,write,phase,setReg,read_put,read_put_other,sz,tag,bound]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,sz,tag,bound] <;> omega

theorem checkK4 (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .k4
      (if (field c 8).toNat = 4 then (.test .write) else (.test .k5)) := by
  intro s h
  obtain ⟨bound,sz,tag⟩ := h.fact
  have path := cmp56 h.toLive h.pc tag
  have mov := h.toLive.writeReg 58 .x6 4 (by simp [scratch]) (by decide)
  have live := mov.jumpedAt 62 160 (decide ((field c 8) = 4))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 4
    · have yes : (field c 8) = 4 := by bv_omega
      simp (disch := decide) only [ok,if_true,jumped,decide_eq_true yes,decide_true,decide_false,
        Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : ¬ ((field c 8) = 4) := by bv_omega
      simp (disch := decide) only [ok,if_false,jumped,decide_eq_false neg,decide_false,decide_true,
        Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : (field c 8).toNat = 4 <;>
      simp (disch := decide) [ok,jumped,Fact,write,phase,setReg,read_put,read_put_other,sz,tag,bound]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,sz,tag,bound] <;> omega

theorem checkK5 (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .k5
      (if (field c 8).toNat = 5 then (.test .closeSize) else (.test .k6)) := by
  intro s h
  obtain ⟨bound,sz,tag⟩ := h.fact
  have path := cmp62 h.toLive h.pc tag
  have mov := h.toLive.writeReg 64 .x6 5 (by simp [scratch]) (by decide)
  have live := mov.jumpedAt 68 182 (decide ((field c 8) = 5))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 5
    · have yes : (field c 8) = 5 := by bv_omega
      simp (disch := decide) only [ok,if_true,jumped,decide_eq_true yes,decide_true,decide_false,
        Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : ¬ ((field c 8) = 5) := by bv_omega
      simp (disch := decide) only [ok,if_false,jumped,decide_eq_false neg,decide_false,decide_true,
        Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : (field c 8).toNat = 5 <;>
      simp (disch := decide) [ok,jumped,Fact,write,phase,setReg,read_put,read_put_other,sz,tag,bound]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,sz,tag,bound] <;> omega

theorem checkK6 (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .k6
      (if (field c 8).toNat = 6 then (.test .code) else (.test .k7)) := by
  intro s h
  obtain ⟨bound,sz,tag⟩ := h.fact
  have path := cmp68 h.toLive h.pc tag
  have mov := h.toLive.writeReg 70 .x6 6 (by simp [scratch]) (by decide)
  have live := mov.jumpedAt 74 190 (decide ((field c 8) = 6))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 6
    · have yes : (field c 8) = 6 := by bv_omega
      simp (disch := decide) only [ok,if_true,jumped,decide_eq_true yes,decide_true,decide_false,
        Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : ¬ ((field c 8) = 6) := by bv_omega
      simp (disch := decide) only [ok,if_false,jumped,decide_eq_false neg,decide_false,decide_true,
        Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : (field c 8).toNat = 6 <;>
      simp (disch := decide) [ok,jumped,Fact,write,phase,setReg,read_put,read_put_other,sz,tag,bound]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,sz,tag,bound] <;> omega

theorem checkK7 (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .k7
      (if (field c 8).toNat = 7 then (.test .code) else (.last .unknown)) := by
  intro s h
  obtain ⟨bound,sz,tag⟩ := h.fact
  have path := cmp74 h.toLive h.pc tag
  have mov := h.toLive.writeReg 76 .x6 7 (by simp [scratch]) (by decide)
  have live := mov.jumpedAt 80 190 (decide ((field c 8) = 7))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 8).toNat = 7
    · have yes : (field c 8) = 7 := by bv_omega
      simp (disch := decide) only [ok,if_true,jumped,decide_eq_true yes,decide_true,decide_false,
        Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : ¬ ((field c 8) = 7) := by bv_omega
      simp (disch := decide) only [ok,if_false,jumped,decide_eq_false neg,decide_false,decide_true,
        Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : (field c 8).toNat = 7 <;>
      simp (disch := decide) [ok,jumped,Fact,write,phase,setReg,read_put,read_put_other,sz,tag,bound]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,sz,tag,bound] <;> omega

theorem checkDatagram (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .datagram
      (if 64 ≤ (field c 0).toNat then (.test .count) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,sz⟩ := h.fact
  have path := cmp82 h.toLive h.pc sz
  have mov := h.toLive.writeReg 86 .x6 64 (by simp [scratch]) (by decide)
  have live := mov.jumpedAt 90 214 (decide ((field c 0).toNat < 64))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : 64 ≤ (field c 0).toNat
    · have yes : ¬ ((field c 0).toNat < 64) := by bv_omega
      simp (disch := decide) only [ok,if_true,jumped,decide_eq_false yes,decide_true,decide_false,
        Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : (field c 0).toNat < 64 := by bv_omega
      simp (disch := decide) only [ok,if_false,jumped,decide_eq_true neg,decide_false,decide_true,
        Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : 64 ≤ (field c 0).toNat <;>
      simp (disch := decide) [ok,jumped,Fact,write,phase,setReg,read_put,read_put_other,sz,bound]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,sz,bound] <;> omega

theorem checkDial (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .dial
      (if (field c 0).toNat = 120 then (.test .peer) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,sz⟩ := h.fact
  have path := cmp118 h.toLive h.pc sz
  have mov := h.toLive.writeReg 122 .x6 120 (by simp [scratch]) (by decide)
  have live := mov.jumpedAt 126 214 (decide ((field c 0) ≠ 120))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 0).toNat = 120
    · have yes : ¬ ((field c 0) ≠ 120) := by bv_omega
      simp (disch := decide) only [ok,if_true,jumped,decide_eq_false yes,decide_true,decide_false,
        Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : (field c 0) ≠ 120 := by bv_omega
      simp (disch := decide) only [ok,if_false,jumped,decide_eq_true neg,decide_false,decide_true,
        Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : (field c 0).toNat = 120 <;>
      simp (disch := decide) [ok,jumped,Fact,write,phase,setReg,read_put,read_put_other,sz,bound]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,sz,bound] <;> omega

theorem checkOpenSize (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .openSize
      (if (field c 0).toNat = 32 then (.last .opened) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,sz⟩ := h.fact
  have path := cmp150 h.toLive h.pc sz
  have mov := h.toLive.writeReg 154 .x6 32 (by simp [scratch]) (by decide)
  have live := mov.jumpedAt 158 214 (decide ((field c 0) ≠ 32))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 0).toNat = 32
    · have yes : ¬ ((field c 0) ≠ 32) := by bv_omega
      simp (disch := decide) only [ok,if_true,jumped,decide_eq_false yes,decide_true,decide_false,
        Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : (field c 0) ≠ 32 := by bv_omega
      simp (disch := decide) only [ok,if_false,jumped,decide_eq_true neg,decide_false,decide_true,
        Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : (field c 0).toNat = 32 <;>
      simp (disch := decide) [ok,jumped,Fact,write,phase,setReg,read_put,read_put_other,sz,bound]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,sz,bound] <;> omega

theorem checkWrite (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .write
      (if 32 ≤ (field c 0).toNat then (.test .length) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,sz⟩ := h.fact
  have path := cmp160 h.toLive h.pc sz
  have mov := h.toLive.writeReg 164 .x6 32 (by simp [scratch]) (by decide)
  have live := mov.jumpedAt 168 214 (decide ((field c 0).toNat < 32))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : 32 ≤ (field c 0).toNat
    · have yes : ¬ ((field c 0).toNat < 32) := by bv_omega
      simp (disch := decide) only [ok,if_true,jumped,decide_eq_false yes,decide_true,decide_false,
        Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : (field c 0).toNat < 32 := by bv_omega
      simp (disch := decide) only [ok,if_false,jumped,decide_eq_true neg,decide_false,decide_true,
        Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : 32 ≤ (field c 0).toNat <;>
      simp (disch := decide) [ok,jumped,Fact,write,phase,setReg,read_put,read_put_other,sz,bound]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,sz,bound] <;> omega

theorem checkCloseSize (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .closeSize
      (if (field c 0).toNat = 24 then (.last .closed) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,sz⟩ := h.fact
  have path := cmp182 h.toLive h.pc sz
  have mov := h.toLive.writeReg 184 .x6 24 (by simp [scratch]) (by decide)
  have live := mov.jumpedAt 188 214 (decide ((field c 0) ≠ 24))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 0).toNat = 24
    · have yes : ¬ ((field c 0) ≠ 24) := by bv_omega
      simp (disch := decide) only [ok,if_true,jumped,decide_eq_false yes,decide_true,decide_false,
        Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : (field c 0) ≠ 24 := by bv_omega
      simp (disch := decide) only [ok,if_false,jumped,decide_eq_true neg,decide_false,decide_true,
        Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : (field c 0).toNat = 24 <;>
      simp (disch := decide) [ok,jumped,Fact,write,phase,setReg,read_put,read_put_other,sz,bound]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,sz,bound] <;> omega

theorem checkCode (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .code
      (if (field c 0).toNat = 32 then (.test .badCode) else (.last .bad)) := by
  intro s h
  obtain ⟨bound,sz⟩ := h.fact
  have path := cmp190 h.toLive h.pc sz
  have mov := h.toLive.writeReg 194 .x6 32 (by simp [scratch]) (by decide)
  have live := mov.jumpedAt 198 214 (decide ((field c 0) ≠ 32))
  refine ⟨_,path,live,?_,?_⟩
  · by_cases ok : (field c 0).toNat = 32
    · have yes : ¬ ((field c 0) ≠ 32) := by bv_omega
      simp (disch := decide) only [ok,if_true,jumped,decide_eq_false yes,decide_true,decide_false,
        Bool.false_eq_true,if_false,setReg,read_put]
      try rfl
    · have neg : (field c 0) ≠ 32 := by bv_omega
      simp (disch := decide) only [ok,if_false,jumped,decide_eq_true neg,decide_false,decide_true,
        Bool.false_eq_true,if_true,setReg,read_put]
      try rfl
  · by_cases ok : (field c 0).toNat = 32 <;>
      simp (disch := decide) [ok,jumped,Fact,write,phase,setReg,read_put,read_put_other,sz,bound]
    all_goals first | omega | split <;> simp (disch := decide) [read_put,read_put_other,sz,bound] <;> omega

end Quic.CheckEvent.RVBody
