import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Push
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

open Quic.CloseTimer.RISCV64 (add_immediate)
open Sail.ConcurrencyInterfaceV1.PreSail

def pushedEvents (k : Public) :=
  [cpu k 0 [],
       cpu k 2 [(.write,(frame k.b).base,8)],
       cpu k 4 [(.write,(Offset (frame k.b).base 8),8)],
       cpu k 6 [(.write,(Offset (frame k.b).base 16),8)],
       cpu k 8 [(.write,(Offset (frame k.b).base 24),8)],
       cpu k 10 [(.write,(Offset (frame k.b).base 32),8)],
       cpu k 12 [(.write,(Offset (frame k.b).base 40),8)],
       cpu k 14 [(.write,(Offset (frame k.b).base 48),8)],
       cpu k 16 [(.write,(Offset (frame k.b).base 56),8)],
       cpu k 18 [(.write,(Offset (frame k.b).base 64),8)],
       cpu k 20 [(.write,(Offset (frame k.b).base 72),8)],
       cpu k 22 [(.write,(Offset (frame k.b).base 80),8)],
       cpu k 24 [(.write,(Offset (frame k.b).base 88),8)],
       cpu k 26 [(.write,(Offset (frame k.b).base 96),8)]]


theorem reserveFrame (c : Call) :
    let t := setReg (setReg (phase c c.g.s 2) .x2 (frame c.g.d.b).base) .PC (Offset c.g.d.b.entry 2)
    Route c c.g.s [cpu c.g.d.key 0 []] t ∧ Saving c 0 2 t := by
  let q := phase c c.g.s 2
  have st : stable c.g c.g.s := ⟨fun _ _ _ => rfl,fun _ _ => rfl,.refl _⟩
  have st' : stable c.g q := st.set .nextPC _ (by simp [scratch])
  have pc : c.g.s.regs.get? .PC = some (Offset c.g.d.b.entry 0) := by simp [Offset,c.loaded.pc]
  have rd : (rX_bits (.Regidx 2)).run q = .ok c.g.d.b.sp q := by
    have sp : q.regs.get? .x2 = some c.g.d.b.sp := (read_put_other _ _ _ _ (by decide)).trans c.loaded.sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ sp]
  have base : c.g.d.b.sp + ((-144 : BitVec 12)).signExtend 64 = (frame c.g.d.b).base := by
    change c.g.d.b.sp + (-144#64) = c.g.d.b.sp-144#64
    bv_omega
  refine ⟨tick (c := c) (i := 0) (t := setReg q .x2 (frame c.g.d.b).base) 0 (by decide) rfl
    (by decide) pc st 2 (by decide +kernel) _ rfl ?_ ?_ ?_,MemoryView.init c.loaded.entry.state,
    (st'.set .x2 _ (by simp [saved])).set .PC _ (by simp [scratch]),fun _ _ => rfl,?_,read_put _ _ _,?_⟩
  · intro op hit;cases hit
  · exact add_immediate (-144) (.Regidx 2) (.Regidx 2) _ rd (by
      change (wX_bits (.Regidx 2) (c.g.d.b.sp + ((-144 : BitVec 12)).signExtend 64)).run q = _
      rw [base];rfl)
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · intro r r2 pc' next
    exact (read_put_other _ _ _ _ pc').trans ((read_put_other _ _ _ _ r2).trans (read_put_other _ _ _ _ next))

theorem prologue (c : Call) :
    ∃ s, At c c.g.d.a.readByte 28 s ∧ s.regs.get? .x10 = some c.g.d.b.state ∧
      s.regs.get? .x11 = some c.g.d.b.request ∧ Route c c.g.s (pushedEvents c.g.d.key) s := by
  obtain ⟨p0,h0⟩ := reserveFrame c
  obtain ⟨p1,h1⟩ := run2 h0
  obtain ⟨p2,h2⟩ := run4 h1
  obtain ⟨p3,h3⟩ := run6 h2
  obtain ⟨p4,h4⟩ := run8 h3
  obtain ⟨p5,h5⟩ := run10 h4
  obtain ⟨p6,h6⟩ := run12 h5
  obtain ⟨p7,h7⟩ := run14 h6
  obtain ⟨p8,h8⟩ := run16 h7
  obtain ⟨p9,h9⟩ := run18 h8
  obtain ⟨p10,h10⟩ := run20 h9
  obtain ⟨p11,h11⟩ := run22 h10
  obtain ⟨p12,h12⟩ := run24 h11
  obtain ⟨p13,h13⟩ := run26 h12
  have path := p0.cons (p1.cons (p2.cons (p3.cons (p4.cons (p5.cons (p6.cons (p7.cons (p8.cons (p9.cons (p10.cons (p11.cons (p12.cons p13))))))))))))
  exact ⟨_,⟨⟨h13.view,h13.stable,h13.frame,h13.sp⟩,h13.pcAt⟩,
    (h13.keep .x10 (by decide) (by decide) (by decide)).trans c.loaded.state,
    (h13.keep .x11 (by decide) (by decide) (by decide)).trans c.loaded.input,path⟩
end Quic.HistoryReserve.RVBody
