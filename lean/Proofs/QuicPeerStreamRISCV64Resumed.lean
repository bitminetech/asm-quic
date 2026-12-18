import Proofs.QuicPeerStreamRISCV64Created
import Proofs.QuicPeerStreamAfterCreate

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes} {i : Nat}

variable {es : List Event}

theorem child_frame (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i)
    (w : StreamNew.Registered.Completed Quic.StreamNew.RISCV64.machine.model a.calls.create (child e k res) es t) :
    AfterCall .linuxRV a.b (bytes a s) (bytes a t) := by
  intro v h
  apply w.preserve v
  change StreamNew.Registered.untouched _ (Quic.StreamNew.RISCV64.buffers (child e k res)) v
  rw [child_buffers]
  exact h

theorem child_spill (e : Loaded load a) (k : Creating a m i s)
    (h : AfterCall .linuxRV a.b (bytes a s) (bytes a t)) :
    Spill (saveBase (buffers a)) (saved a) (bytes a t) := by
  intro j hj
  have cell := save_cell e j hj
  change j < 13 at hj
  have pos := (e.geometry.slot (n := 8) (save_position a j)
    (by simp only [Registered.frame]; omega)
    (by decide) (by omega)).2.1
  exact (h.word e.geometry cell (by unfold buffers at *;omega)).trans (k.spill j hj)

structure Resumed (a : Invocation) (i : Nat) (s : RAMMachine) extends Shifted a (bytes a s) s where
  pc : s.regs.get? .PC = some (address (buffers a).entry 152)
  bit : HasWord s 18 (BitVec.ofNat 64 (initiator a.input))
  limit : HasWord s 19 (BitVec.ofNat 64 (ordinal a.input))
  current : HasWord s 20 (BitVec.ofNat 64 i)

theorem child_control (grant : CreateLease a) (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i)
    (w : StreamNew.Registered.Completed Quic.StreamNew.RISCV64.machine.model a.calls.create (child e k res) es t) : Resumed a i t := by
  have h := child_frame e k res w
  have spill := child_spill e k (t := t) h
  have d := Quic.StreamNew.RISCV64.precise_return (create_loaded grant e k res) w
  have abi := d.abi
  have pc := d.pc
  rw [child_buffers] at pc
  have out : t.regs.get? .PC = some (address (buffers a).entry 152) := by
    change t.regs.get? .PC = some (a.b.createRet .linuxRV) at pc
    rw [create_offset a] at pc
    exact pc
  have owner := (h.owner e.geometry).trans k.owner
  have f := k.frame.1
  have frame : Framed a t := by
    refine ⟨⟨?_,fun i hi => (f.ram i hi).trans (abi.2.2.1 i hi),
      fun i hi => abi.2.2.2 i (f.retains i hi)⟩,?_⟩
    · exact fun r hr => (f.regs r hr).trans (abi.2.1 r (fun bad => hr (.inl (bad.imp_right fun h => .inr (.inr (.inr h))))))
    · exact fun v away => (h v (e.geometry.outsideCreate away)).trans (k.frame.2 v away)
  have regs : ∀ j, ¬ StreamNew.RISCV64.volatileReg j → s.regs.get? j = t.regs.get? j := abi.2.1
  refine ⟨⟨frame,fun _ _ => rfl,spill,?_,?_,?_,?_,owner⟩,out,?_,?_,?_⟩
  · change t.regs.get? .x2 = some (frameBase (buffers a))
    rw [← regs _ (by simp [StreamNew.RISCV64.volatileReg,ScratchRegister]),child_stack a]
    exact k.sp
  · change t.regs.get? .x22 = some (a.b.state)
    rw [← regs _ (by simp [StreamNew.RISCV64.volatileReg,ScratchRegister])]
    exact k.state
  · change t.regs.get? .x21 = some (a.b.output)
    rw [← regs _ (by simp [StreamNew.RISCV64.volatileReg,ScratchRegister])]
    exact k.output
  · change t.regs.get? .x9 = some (connPtr a.input + 2040)
    rw [← regs _ (by simp [StreamNew.RISCV64.volatileReg,ScratchRegister])]
    exact k.conn
  · change t.regs.get? .x18 = some (BitVec.ofNat 64 (initiator a.input))
    rw [← regs _ (by simp [StreamNew.RISCV64.volatileReg,ScratchRegister])]
    exact k.bit
  · change t.regs.get? .x19 = some (BitVec.ofNat 64 (ordinal a.input))
    rw [← regs _ (by simp [StreamNew.RISCV64.volatileReg,ScratchRegister])]
    exact k.limit
  · change t.regs.get? .x20 = some (BitVec.ofNat 64 i)
    rw [← regs _ (by simp [StreamNew.RISCV64.volatileReg,ScratchRegister])]
    exact k.current

theorem child_outcome (grant : CreateLease a) (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i)
    (w : StreamNew.Registered.Completed Quic.StreamNew.RISCV64.machine.model a.calls.create (child e k res) es t) :
    HasWord t 10 (StreamNew.status a.input.layout res.model) ∧
    Agree a.b.extent (view (bytes a t) a.b.state)
      (StreamNew.result a.input.layout res.model (encode a.input.layout (initiator a.input) i)) := by
  have d := Quic.StreamNew.RISCV64.precise_return (create_loaded grant e k res) w
  have v := d.view
  have ret := d.exactStatus
  unfold Quic.StreamNew.RISCV64.original Quic.StreamNew.RISCV64.request at v
  unfold Quic.StreamNew.RISCV64.original at ret
  rw [child_buffers,child_layout] at v ret
  have eq : Agree a.b.extent (view (bytes a t) a.b.state)
      (StreamNew.result a.input.layout (view (bytes a s) a.b.state)
        (view (bytes a s) (a.b.localBase .linuxRV))) := v
  have code : HasWord t 10 (StreamNew.status a.input.layout (view (bytes a s) a.b.state)) := ret
  have same := (k.view.agree e.geometry).trans res.same
  have bounds := res.directory.bounds
  refine ⟨?_,eq.trans (same.result bounds ?_)⟩
  · unfold StreamNew.status at code ⊢
    rw [same.choice bounds] at code
    exact code
  · exact (k.prepared.decode e.geometry res.ok).trans
      (decoded bounds (initiatorBound a.input) res.ok).symm

end Quic.PeerStream.RISCV64
