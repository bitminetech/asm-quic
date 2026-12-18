import Proofs.QuicOnStopSendingRISCV64Execute
import Proofs.QuicOnStopSendingSafe


noncomputable section
namespace Quic.OnStopSending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Exiting (a : Invocation) (s : RAMMachine) : Prop where
  base : Epilogue a (bytes a s) s
  pc : s.regs.get? .PC = some (address (buffers a).entry 106)
  status : HasWord s 10 0

theorem dropBack (e : Loaded load a) (lease : DropLease a) (k : Dropping a s)
    {q : InputAt a s} {es : List Event} (done : FinishedDrop a s q es t) :
    Exiting a t ∧ wordAt (bytes a t) a.b.output = BitVec.ofNat 64 (result a).error ∧
      wordAt (bytes a t) (a.b.output+8) = BitVec.ofNat 64 (result a).offset := by
  have g := e.geometry
  have coords := dropCoords e k q
  have back := dropReturn e.located e.link e.incoming.1
  have kept := done.memory
  rw [coords] at kept
  have link : a.b.dropResume .linuxRV = (buffers a).entry + BitVec.ofNat 64 106 := by rfl
  have savedMem : Kept .linuxRV a.b (bytes a s) (bytes a t) :=
    fun v hv => kept v (fun bad => bad hv)
  have abi : ResidentFrame a.footprint s t := done.abi.2
  have frame : Framed a t := by
    have f := k.frame.1
    refine ⟨⟨?_,fun i hi => (f.ram i hi).trans (abi.ram i hi),
      fun i hi => abi.retains i (f.retains i hi)⟩,?_⟩
    · exact fun r hr => (f.regs r hr).trans (abi.regs r (fun bad => hr (.inl (.inl bad))))
    · intro v away
      exact (savedMem v (g.dropKeeps away.2.1 (fun st => away.2.2 (submem g.innerScratch st)))).trans
        (k.frame.2 v away)
  refine ⟨?_,(savedMem.answer g g.answerWords.1).trans k.after.code,
    (savedMem.answer g g.answerWords.2.1).trans k.after.offset⟩
  have h := savedMem.after g
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes a t) := by
    intro j hj
    apply Eq.trans _ (k.spill j hj)
    apply h.word e.geometry (save_cell e j hj)
    rw [save_address e j hj]
    unfold saveBase

    rw [frame_eq (buffers a)]
    exact Nat.le_add_right _ _
  have pc := done.abi.1
  change t.regs.get? .PC = some (StreamDrop.Registered.continuation a.calls.drop) at pc
  rw [← back,link] at pc
  refine ⟨⟨frame,fun _ _ => rfl,spill,?_⟩,pc,done.exactStatus⟩
  change t.regs.get? .x2 = some (frameBase (buffers a))
  rw [← abi.regs _ (by simp [ScratchRegister]),child_stack a]
  exact k.sp

end Quic.OnStopSending.RISCV64
