import Proofs.QuicFrameCloseRISCV64DrainPlan

noncomputable section
namespace Quic.FrameClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem bodyReg {r : Register} (keep : ¬ duringCall r) :
    Quic.CloseTimer.RISCV64.maintained r := by
  unfold Quic.CloseTimer.RISCV64.maintained
  repeat' apply And.intro
  all_goals intro eq;subst r;exact keep (by simp [duringCall,volatileReg,ScratchRegister])

theorem drainFrame (e : Loaded load a) (h : DrainReady a s)
    {code : Address} (ok : peerCode a.b.app (packetBytes a.b (original a)) = some code)
    (value : wordAt (bytes a s) (a.b.peer .linuxRV) = code)
    {es} (w : drainWitness a s t es) :
    Control a (after a.b (original a)) t ∧ t.regs.get? .PC = some (address (buffers a).entry 86) ∧
      HasWord t 10 (0) := by
  have c := h.held
  have inputs := drainInputs e h value
  obtain ⟨xs,plan,matchStores⟩ := memoryPlan e h inputs
  have mem : t.mem = (Quic.ConnDrain.RISCV64.expectedMemory (drainState a s).placement (drainState a s).call).mem := by
    have same : (fun z : RAMMachine => t.mem = z.mem) =
        (fun z : RAMMachine => (Quic.ConnDrain.RISCV64.expectedMemory (drainState a s).placement (drainState a s).call).mem = z.mem) := w.2.1.2.2.1
    exact (congrFun same t ▸ (rfl : t.mem = t.mem) : (Quic.ConnDrain.RISCV64.expectedMemory (drainState a s).placement (drainState a s).call).mem = t.mem).symm
  rw [plan] at mem
  obtain ⟨stable,bytesEq⟩ := storeFold e matchStores.safe s
  have stored := (bytes_mem_congr (a := a) (s := t) (t := memoryStores a s xs) mem).trans bytesEq
  have abi : Quic.ConnDrain.RISCV64.Abi (drainState a s).placement (drainState a s).call t := w.2.1.2.2.2
  obtain ⟨saved,pc,_,sp,status⟩ := abi
  have regs : ∀ r, Quic.CloseTimer.RISCV64.maintained r → t.regs.get? r = s.regs.get? r := saved.regs
  have frame : Framed a t := by
    refine ⟨⟨fun r hr => (c.frame.1.regs r hr).trans (regs r (bodyReg hr)).symm,
      ?_,fun i hi => saved.retains i (c.frame.1.retains i hi)⟩,?_⟩
    · intro i hi
      rw [mem]
      exact (c.frame.1.ram i hi).trans (stable i hi)
    · intro v hv
      rw [stored,unchangedByte e.geometry matchStores.safe (.inl hv)]
      exact c.frame.2 _ hv
  have sp' : t.regs.get? .x2 = some (a.b.childSP .linuxRV) := sp
  rw [← drainStack h] at sp'
  refine ⟨⟨frame,?_,?_,sp'.trans c.sp,?_,?_,?_⟩,pc,status⟩
  · rw [stored,afterAccepted ok]
    exact matchStores.agrees _ _ c.view
  · rw [stored]
    exact storeSpill e h matchStores.safe
  · exact (regs .x9 (by simp [Quic.CloseTimer.RISCV64.maintained])).trans c.state
  · exact (regs .x18 (by simp [Quic.CloseTimer.RISCV64.maintained])).trans c.now
  · exact (regs .x19 (by simp [Quic.CloseTimer.RISCV64.maintained])).trans c.request

end Quic.FrameClose.RISCV64
