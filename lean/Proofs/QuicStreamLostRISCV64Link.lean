import Proofs.QuicCloseTimerRISCV64Prefix
import Proofs.QuicStreamLostRISCV64Args
noncomputable section
namespace Quic.StreamLoss.RVBody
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

theorem destination (c : Call) :
    Offset c.g.d.b.entry 100 + 60 = c.g.d.b.target ∧ c.g.d.b.resume .linuxRV = Offset c.g.d.b.entry 104 := by
  constructor
  · rw [← c.g.d.loaded.target,c.g.d.childLoad.entryIdentity,c.g.d.loaded.callee,
      c.g.d.loaded.slide,← c.g.d.loaded.pc,c.g.d.load.entryIdentity,c.g.d.loaded.origin]
    simp only [Quic.StreamLost.Linked.entry,RangesAdd.Registered.linkedEntry,Offset] <;> bv_omega
  · simp only [Buffers.resume,Buffers.callPC,Quic.StreamLost.Linked.branch,Put24.Contract.Profile.callLength,Offset] <;> bv_omega

open Quic.CloseTimer.RISCV64 (jump_link)

variable {data : Bytes}

def invoke (c : Call) (s : RAMMachine) (next : Nat) (dest link : Address) :=
  setReg (setReg (setReg (phase c s next) .nextPC dest) .x1 link) .PC dest

theorem rangeCall (h : At c data 100 s) :
    Tracked c s [cpu c.g.d.key 100 []] (invoke c s 104 c.g.d.b.target (c.g.d.b.resume .linuxRV)) ∧
    Ready c data (invoke c s 104 c.g.d.b.target (c.g.d.b.resume .linuxRV)) := by
  let q := phase c s 104
  have st := h.1.phaseAt 104
  obtain ⟨target,link⟩ := destination c
  rw [link]
  have aligned : Sail.BitVec.access c.g.d.b.target 0 = 0#1 := by
    rw [← c.g.d.loaded.target,c.g.d.childLoad.entryIdentity,c.g.d.loaded.callee,
      c.g.d.childLoad.elfFixed (Or.inr (Or.inr rfl))]
    decide +kernel
  refine ⟨tick (c := c) (i := 100) (t := setReg (setReg q .nextPC c.g.d.b.target) .x1
    (Offset c.g.d.b.entry 104))
    (((phase_present c s 104).trans (Quic.HeapFree.RISCV64.present_put _ _ _)).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 37 (by decide) rfl (by decide) h.2 h.1.stable 104
      (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have pc : q.regs.get? .PC = some (Offset c.g.d.b.entry 100) :=
      (read_put_other _ _ _ _ (by decide)).trans h.2
    have dest : Offset c.g.d.b.entry 100 + (60 : BitVec 21).signExtend 64 = c.g.d.b.target := target
    have effect := jump_link (60) _ (Offset c.g.d.b.entry 104) pc (read_put _ _ _)
      (by rw [dest];exact aligned) (c.loaded.live q st.stable).2.1
    rw [dest] at effect
    exact effect
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (((st.set .nextPC c.g.d.b.target (by simp [scratch]) (by decide)).set
      .x1 (Offset c.g.d.b.entry 104) (by simp [saved]) (by decide)).set
      .PC c.g.d.b.target (by simp [scratch]) (by decide))

end Quic.StreamLoss.RVBody
