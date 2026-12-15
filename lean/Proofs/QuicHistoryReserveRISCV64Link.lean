import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Stack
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

open Quic.CloseTimer.RISCV64 (jump_link)

variable {data : Bytes}

def invoke (c : Call) (s : RAMMachine) (next : Nat) (dest link : Address) :=
  setReg (setReg (setReg (phase c s next) .nextPC dest) .x1 link) .PC dest

theorem freeCall (h : At c data 308 s) :
    Route c s [cpu c.g.d.key 308 []] (invoke c s 312 c.g.d.b.release (HeapFree.Registered.returnPC c.g.d.freeLoad)) ∧
    Ready c data (invoke c s 312 c.g.d.b.release (HeapFree.Registered.returnPC c.g.d.freeLoad)) := by
  let q := phase c s 312
  have st := h.1.phaseAt 312
  obtain ⟨target,link⟩ := freeLink c
  rw [link]
  have aligned : Sail.BitVec.access c.g.d.b.release 0 = 0#1 := by
    have l := c.loaded.entry.loaded
    rw [← target,← l.pc,c.g.d.load.entryIdentity,l.origin,c.g.d.load.elfFixed (Or.inr (Or.inr rfl))]
    decide +kernel
  refine ⟨tick (c := c) (i := 308) (t := setReg (setReg q .nextPC c.g.d.b.release) .x1
    (Offset c.g.d.b.entry 312)) 103 (by decide) rfl (by decide) h.2 h.1.stable 312
      (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have pc : q.regs.get? .PC = some (Offset c.g.d.b.entry 308) :=
      (read_put_other _ _ _ _ (by decide)).trans h.2
    have dest : Offset c.g.d.b.entry 308 + (-64068 : BitVec 21).signExtend 64 = c.g.d.b.release := target
    have effect := jump_link (-64068) _ (Offset c.g.d.b.entry 312) pc (read_put _ _ _)
      (by rw [dest];exact aligned) (c.loaded.live q st.stable).2.1
    rw [dest] at effect
    exact effect
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (((st.set .nextPC c.g.d.b.release (by simp [scratch]) (by decide)).set
      .x1 (Offset c.g.d.b.entry 312) (by simp [saved]) (by decide)).set
      .PC c.g.d.b.release (by simp [scratch]) (by decide))

theorem allocCall (h : At c data 206 s) :
    Route c s [cpu c.g.d.key 206 []] (invoke c s 210 c.g.d.b.allocator (HeapAlloc.Registered.returnPC c.g.d.allocLoad)) ∧
    Ready c data (invoke c s 210 c.g.d.b.allocator (HeapAlloc.Registered.returnPC c.g.d.allocLoad)) := by
  let q := phase c s 210
  have st := h.1.phaseAt 210
  obtain ⟨target,link⟩ := allocLink c
  rw [link]
  have aligned : Sail.BitVec.access c.g.d.b.allocator 0 = 0#1 := by
    have l := c.loaded.entry.loaded
    rw [← target,← l.pc,c.g.d.load.entryIdentity,l.origin,c.g.d.load.elfFixed (Or.inr (Or.inr rfl))]
    decide +kernel
  refine ⟨tick (c := c) (i := 206) (t := setReg (setReg q .nextPC c.g.d.b.allocator) .x1
    (Offset c.g.d.b.entry 210)) 70 (by decide) rfl (by decide) h.2 h.1.stable 210
      (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have pc : q.regs.get? .PC = some (Offset c.g.d.b.entry 206) :=
      (read_put_other _ _ _ _ (by decide)).trans h.2
    have dest : Offset c.g.d.b.entry 206 + (-64206 : BitVec 21).signExtend 64 = c.g.d.b.allocator := target
    have effect := jump_link (-64206) _ (Offset c.g.d.b.entry 210) pc (read_put _ _ _)
      (by rw [dest];exact aligned) (c.loaded.live q st.stable).2.1
    rw [dest] at effect
    exact effect
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (((st.set .nextPC c.g.d.b.allocator (by simp [scratch]) (by decide)).set
      .x1 (Offset c.g.d.b.entry 210) (by simp [saved]) (by decide)).set
      .PC c.g.d.b.allocator (by simp [scratch]) (by decide))

end Quic.HistoryReserve.RVBody
