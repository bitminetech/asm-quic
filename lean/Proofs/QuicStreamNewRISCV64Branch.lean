import Proofs.QuicStreamNewRISCV64Execute

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

def branchLog (p : Buffers) : List Event :=
  [⟨p.entry + 60, 4, []⟩]

structure Chosen (a : Invocation) (s : RAMMachine) (i : Nat) : Prop where
  control : Control a (reserve a.input.layout (original a) i) s
  pc : s.regs.get? .PC = some (address (buffers a).entry 62)
  req : HasWord s 8 ((buffers a).offset)
  base : HasWord s 20 (ptr (buffers a) a.input.layout.base.table)
  output : wordAt (bytes a s) (outputCell (buffers a)) = BitVec.ofNat 64 (i * StreamAt.stride)

theorem exhausted_exit (e : Loaded load a) (k : Allocated a s)
    (pick : selected a.input.layout (original a) = none) :
    ∃ t, Runs a (branchLog (buffers a) ++ exitLog (buffers a)) s t ∧
      Done a (result a.input.layout (original a) (request a)) t := by
  have c := k.control
  have status : StreamNew.status a.input.layout (original a) = 1 := by
    rw [StreamNew.status,pick]; rfl
  have value := k.status
  rw [status] at value
  have p := c.atPC e (off := 60) k.pc
  have br := one_branch e p (by decide) (lhs := 10) (rhs := 0) (target := 200)
    .ne 140 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) value rfl rfl
    (pc_relative _ _ rfl) (by decide)
  let u := jumpStep load.actualEntry 60 s (address load.actualEntry 200)
  have atU : At (a := a) load u 200 := br.2
  have run : Runs a (branchLog (buffers a)) s u := by
    have first := br.1
    simp only [observe,e.width] at first
    rw [branchLog,e.entry]
    exact first
  have pc : u.regs.get? .PC = some (address (buffers a).entry 200) := by rw [e.entry]; exact atU.pc
  have ctl : Control a (afterAlloc a.input.layout (original a)) u :=
    ⟨c.frame.mem atU.frame rfl,c.view,c.spill,jump_keeps c.sp (by decide) (by decide),
      jump_keeps c.state (by decide) (by decide)⟩

  obtain ⟨t,ret,done⟩ := restore_exit e ctl pc (jump_keeps k.status (by decide) (by decide))
  refine ⟨t,run.append ret,?_⟩
  rw [afterAlloc,pick] at done
  rw [result,pick]
  exact done

theorem chosen_slot (e : Loaded load a) (k : Allocated a s) {i : Nat}
    (pick : selected a.input.layout (original a) = some (i * StreamAt.stride)) :
    ∃ t, Runs a (branchLog (buffers a)) s t ∧ Chosen a t i := by
  have c := k.control
  have status : StreamNew.status a.input.layout (original a) = 0 := by
    rw [StreamNew.status,pick]; rfl
  have value := k.status
  rw [status] at value

  have view := c.view
  rw [afterAlloc,pick] at view
  dsimp only at view
  rw [Nat.mul_div_cancel _ (by decide : 0 < StreamAt.stride)] at view
  have p := c.atPC e (off := 60) k.pc
  have br := one_branch e p (by decide) (lhs := 10) (rhs := 0) (target := 200)
    .ne 140 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) value rfl rfl
    (pc_relative _ _ rfl) (by decide)
  let u := skipStep load.actualEntry 60 s
  have atU : At (a := a) load u 62 := br.2
  have run : Runs a (branchLog (buffers a)) s u := by
    have first := br.1
    simp only [observe,e.width] at first
    rw [branchLog,e.entry]
    exact first
  have pc : u.regs.get? .PC = some (address (buffers a).entry 62) := by rw [e.entry]; exact atU.pc
  have ctl : Control a (reserve a.input.layout (original a) i) u :=
    ⟨c.frame.mem atU.frame rfl,view,c.spill,skip_keeps c.sp (by decide) (by decide),
      skip_keeps c.state (by decide) (by decide)⟩
  exact ⟨u,run,⟨ctl,pc,skip_keeps k.req (by decide) (by decide),skip_keeps k.base (by decide) (by decide),
    k.output _ pick⟩⟩

end Quic.StreamNew.RISCV64
