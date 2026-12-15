import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Return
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


open HeapAlloc.RISCV64 (patch)

structure Saving (c : Call) (j pc : Nat) (s : RAMMachine) : Prop where
  view : View c c.g.d.a.readByte j s
  stable : stable c.g s
  frame : Frame c s
  sp : s.regs.get? .x2 = some (RVBody.frame c.g.d.b).base
  pcAt : s.regs.get? .PC = some (Offset c.g.d.b.entry pc)
  keep : ∀ r, r ≠ .x2 → r ≠ .PC → r ≠ .nextPC → s.regs.get? r = c.g.s.regs.get? r

theorem stackWrite (c : Call) {j : Nat} (hj : j < 13) :
    canWrite c.g.d.b (savedAt c.g.d j) 8 := by
  have top : 8*j+8 ≤ stackLimit .linuxRV := by change _ ≤ 144;omega
  exact ⟨.inr rfl, (stackRead c hj).2.1,.inr (slotWithin c.g.d top)⟩

theorem readOrig (c : Call) (r : Register) [Inhabited (RegisterType r)] (hr : r ∈ saved) :
    c.g.s.regs.get? r = some (reg c.g.s r) := by
  have h := c.loaded.registers r hr
  unfold reg
  cases eq : c.g.s.regs.get? r <;> simp [eq] at *

def save (c : Call) (s : RAMMachine) (j n : Nat) :=
  patch (phase c s n) (c.g.physical (savedAt c.g.d j)) 8 (savedValue c.g.s j)

theorem saveOne {j pc : Nat} (h : Saving c j pc s) (hj : j < 13) (n : Nat) :
    Saving c (j+1) n (setReg (save c s j n) .PC (Offset c.g.d.b.entry n)) := by
  have control := patchControl c (phase c s n) (savedAt c.g.d j) (savedValue c.g.s j) (stackWrite c hj)
  have st : stable c.g (phase c s n) := h.stable.set .nextPC _ (by simp [scratch])
  have fr : Frame c (phase c s n) := h.frame
  have stable' : stable c.g (save c s j n) := st.extend (restrictFrame control)
  have fr' : Frame c (save c s j n) := fr.extend control
  refine ⟨?_,stable'.set .PC _ (by simp [scratch]),fr',?_,read_put _ _ _,?_⟩
  · have lt : j < saveCount .linuxRV := hj
    change MemoryView _ _ _ _ _ (mappedBytesView _ (patch (phase c s n) _ 8 _))
    rw [putView c _ _ _ (savedFits c.g.d lt) (stackWrite c hj)]
    exact h.view.save lt
  · exact (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans h.sp)
  · intro r r2 pc' next
    exact (read_put_other _ _ _ _ pc').trans ((read_put_other _ _ _ _ next).trans (h.keep r r2 pc' next))

theorem writeSaved {j pc : Nat} (h : Saving c j pc s) (hj : j < 13) (n : Nat)
    (imm : BitVec 12) (r : regidx) (eq : sign_extend (m := 64) imm = BitVec.ofNat 64 (8*j))
    (rd : (rX_bits r).run (phase c s n) = .ok (savedValue c.g.s j) (phase c s n)) :
    (execute_STORE imm r (.Regidx 2) 8).run (phase c s n) = .ok (.Retire_Success ()) (save c s j n) := by
  have st : stable c.g (phase c s n) := h.stable.set .nextPC _ (by simp [scratch])
  have get : (phase c s n).regs.get? .x2 = some (frame c.g.d.b).base :=
    (read_put_other _ _ _ _ (by decide)).trans h.sp
  have sp : (rX_bits (.Regidx 2)).run (phase c s n) = .ok (frame c.g.d.b).base (phase c s n) := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ get]
  have addr : (frame c.g.d.b).base + sign_extend (m := 64) imm = savedAt c.g.d j := by rw [eq];rfl
  have scope : canWrite c.g.d.b ((frame c.g.d.b).base + sign_extend (m := 64) imm) 8 := by
    rw [addr];exact stackWrite c hj
  have step := storeWord c st imm _ r _ _ sp rd scope scope.2.1
  rw [addr] at step
  exact step
end Quic.HistoryReserve.RVBody
