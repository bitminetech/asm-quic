import Proofs.QuicHistoryReserveRing
import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Older
noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.CloseTimer.RISCV64 (add_immediate)

theorem run118 {data : Bytes} {x : Address} (P : Prop) [Decidable P] (h : At c data 118 s)
    (left : s.regs.get? .x29 = some x) (eq : x = 0 ↔ P) :
    let pc := if P then 160 else 122
    let q := phase c s 122
    let t := setReg (if P then phase c q 160 else q) .PC (Offset c.g.d.b.entry pc)
    Route c s [cpu c.g.d.key 118 []] t ∧ At c data pc t := by
  let q := phase c s 122
  have f := h.1.phaseAt 122
  have a : q.regs.get? .x29 = some x := (read_put_other _ _ _ _ (by decide)).trans left
  have rd : (rX_bits (.Regidx 29)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x29 _ a]
  have rd' : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
  by_cases ok : P
  · simp only [if_pos ok]
    refine ⟨tick (c := c) (i := 118) (t := phase c q 160) 40 (by decide) rfl
      (by decide) h.2 h.1.stable 122 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),
      (f.phaseAt 160).atPC 160⟩
    · intro op hit;cases hit
    · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 118) :=
        (read_put_other _ _ _ _ (by decide)).trans h.2
      have delta : Offset c.g.d.b.entry 118 + sign_extend (m := 64) (42 : BitVec 13) =
          Offset c.g.d.b.entry 160 := by
        change c.g.d.b.entry + 118#64 + (42#64) = c.g.d.b.entry + 160#64
        bv_omega
      have permit := permit_jump q (Offset c.g.d.b.entry 160) (alignedCode c (by decide))
        (c.loaded.live q f.stable).2.1
      change (execute_BTYPE (42) (.Regidx 0) (.Regidx 29) .BEQ).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',beq_iff_eq,eq,ok,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
  · simp only [if_neg ok]
    refine ⟨tick (c := c) (i := 118) (t := q) 40 (by decide) rfl
      (by decide) h.2 h.1.stable 122 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),f.atPC 122⟩
    · intro op hit;cases hit
    · change (execute_BTYPE (42) (.Regidx 0) (.Regidx 29) .BEQ).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',beq_iff_eq,eq,ok,if_false]
      all_goals rfl

theorem run160 {data : Bytes} (h : At c data 160 s) :
    let t := setReg (setReg (phase c s 162) .x22 (0#64)) .PC (Offset c.g.d.b.entry 162)
    Route c s [cpu c.g.d.key 160 []] t ∧ At c data 162 t := by
  let q := phase c s 162
  refine ⟨tick (c := c) (i := 160) (t := setReg q .x22 (0#64)) 53 (by decide) rfl
    (by decide) h.2 h.1.stable 162 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 0 (.Regidx 0) (.Regidx 22) 0 rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 162).set .x22 (0#64) (by simp [scratch,saved]) (by decide)).atPC 162

theorem run162 {data : Bytes} (h : At c data 162 s) :
    let t := setReg (phase c (phase c s 164) 182) .PC (Offset c.g.d.b.entry 182)
    Route c s [cpu c.g.d.key 162 []] t ∧ At c data 182 t := by
  let q := phase c s 164
  refine ⟨tick (c := c) (i := 162) (t := phase c q 182) 54 (by decide) rfl
    (by decide) h.2 h.1.stable 164 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),?_⟩
  · intro op hit;cases hit
  · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 162) :=
      (read_put_other _ _ _ _ (by decide)).trans h.2
    have delta : Offset c.g.d.b.entry 162 + sign_extend (m := 64) (20 : BitVec 21) =
        Offset c.g.d.b.entry 182 := by
      change c.g.d.b.entry + 162#64 + (20#64) = c.g.d.b.entry + 182#64
      bv_omega
    have permit := permit_jump q (Offset c.g.d.b.entry 182) (alignedCode c (by decide))
      (c.loaded.live q (h.1.phaseAt 164).stable).2.1
    have next : q.regs.get? .nextPC = some (Offset c.g.d.b.entry 164) := read_put _ _ _
    change (execute_JAL (20) (.Regidx 0)).run q = _
    simp only [execute_JAL,get_next_pc,run_bind,run_read q .nextPC _ next,run_read q .PC _ staged,delta,permit]
    rfl
  · exact ((h.1.phaseAt 164).phaseAt 182).atPC 182

def ringTest (k : Public) := [cpu k 118 []]

theorem testRing {i : Nat} (hi : i ≤ c.g.d.a.ring.length)
    (h : Invariant c (.ring i) c.g.d.a.readByte s) :
    ∃ t, At c c.g.d.a.readByte (if i = c.g.d.a.ring.length then 160 else 122) t ∧
      Registers c t (.ring i) ∧ Route c s (ringTest c.g.d.key) t := by
  obtain ⟨ready,pc,r₁,r₂,r₃,r₄,r₅,r₆,base,ptr,cnt,src⟩ := h
  have hs : At c c.g.d.a.readByte 118 s := ⟨ready,pc⟩
  obtain ⟨p,hp⟩ := run118 (i = c.g.d.a.ring.length) hs cnt (noSlots c.g.d hi)
  refine ⟨_,hp,?_,p⟩
  by_cases eq : i = c.g.d.a.ring.length <;>
    simp (config := {decide := true}) [Registers,eq,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r₁,r₂,r₃,r₄,r₅,r₆,base,ptr,cnt,src]

theorem endRing (empty : Registered.cutoff c.g.d.a.ring = none)
    (h : Invariant c (.ring c.g.d.a.ring.length) c.g.d.a.readByte s) :
    Reaches c s .ringEnd .count c.g.d.a.readByte := by
  obtain ⟨b,hb,regs,first⟩ := testRing (Nat.le_refl _) h
  rw [if_pos rfl] at hb
  obtain ⟨r₁,r₂,r₃,r₄,r₅,_,_,_,_,src⟩ := regs
  obtain ⟨zero,old⟩ := ringStop c.g.d empty
  obtain ⟨p,hp⟩ := run160 hb
  obtain ⟨q,hq⟩ := run162 hp
  have path := Route.append first (p.cons q)
  refine finishBlock ⟨hq.1,hq.2,?_⟩ path trivial
  simp (config := {decide := true}) [Registers,phase,setReg,Quic.RISCV64.LinuxRAM.put,
    Std.ExtDHashMap.get?_insert,r₁,r₂,r₃,r₄,r₅,src,← zero,old]
end Quic.HistoryReserve.RVBody
