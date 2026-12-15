import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64RingGate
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

theorem run140 {data : Bytes} {i : Nat} {p : Address}
    (h : At c data 140 s) (ptr : s.regs.get? .x28 = some p)
    (eq : Offset p 8 = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (setReg (phase c s 144) .x30 (word data i)) .PC (Offset c.g.d.b.entry 144)
    Route c s [cpu c.g.d.key 140 [(.read,Offset p 8,8)]] t ∧ At c data 144 t := by
  let q := phase c s 144
  have ready := h.1.phaseAt 144
  have access : canRead c.g.d.b (Offset p 8) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x28 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 28)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x28 _ get]
  have ea : p + sign_extend (m := 64) (8 : BitVec 12) = Offset c.g.d.b.state i := by
    exact eq
  refine ⟨tick (c := c) (i := 140) (t := setReg (phase c s 144) .x30 (word data i)) 46 (by decide) rfl
    (by decide) h.2 h.1.stable 144 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset p 8,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact loadRam ready 8 (.Regidx 28) (.Regidx 30) p rd ea fit rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x30 (word data i) (by simp [scratch]) (by decide)).atPC 144

theorem run144 {data : Bytes} (h : At c data 144 s) :
    let t := setReg (phase c (phase c s 146) 164) .PC (Offset c.g.d.b.entry 164)
    Route c s [cpu c.g.d.key 144 []] t ∧ At c data 164 t := by
  let q := phase c s 146
  refine ⟨tick (c := c) (i := 144) (t := phase c q 164) 47 (by decide) rfl
    (by decide) h.2 h.1.stable 146 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),?_⟩
  · intro op hit;cases hit
  · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 144) :=
      (read_put_other _ _ _ _ (by decide)).trans h.2
    have delta : Offset c.g.d.b.entry 144 + sign_extend (m := 64) (20 : BitVec 21) =
        Offset c.g.d.b.entry 164 := by
      change c.g.d.b.entry + 144#64 + (20#64) = c.g.d.b.entry + 164#64
      bv_omega
    have permit := permit_jump q (Offset c.g.d.b.entry 164) (alignedCode c (by decide))
      (c.loaded.live q (h.1.phaseAt 146).stable).2.1
    have next : q.regs.get? .nextPC = some (Offset c.g.d.b.entry 146) := read_put _ _ _
    change (execute_JAL (20) (.Regidx 0)).run q = _
    simp only [execute_JAL,get_next_pc,run_bind,run_read q .nextPC _ next,run_read q .PC _ staged,delta,permit]
    rfl
  · exact ((h.1.phaseAt 146).phaseAt 164).atPC 164

theorem found {i : Nat} (hi : i < c.g.d.a.ring.length) (yes : qualified c.g.d.a.ring[i] = true)
    (h : Invariant c (.ring i) c.g.d.a.readByte s) :
    Reaches c s (.ringFound i) (.history c.g.d.a.ring[i].time 0) c.g.d.a.readByte := by
  obtain ⟨b,hb,regs,first⟩ := ringGate hi h
  rw [if_pos yes] at hb
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,_,ptr,_,src⟩ := regs
  have span := (slotSpan c.g.d hi).part (w := 8) 8 (by decide) (by decide)
  obtain ⟨p,hp⟩ := run140 hb ptr (offPlus _ _ 8) span
  obtain ⟨last,ht⟩ := run144 hp
  have path := Route.append first (p.cons last)
  refine finishBlock ⟨ht.1,ht.2,?_⟩ path trivial
  simp (config := {decide := true}) [Registers,phase,setReg,Quic.RISCV64.LinuxRAM.put,
    Std.ExtDHashMap.get?_insert,r₁,r₂,r₃,r₄,r₅,r₆,src,foundTime c.g.d hi]
end Quic.HistoryReserve.RVBody
