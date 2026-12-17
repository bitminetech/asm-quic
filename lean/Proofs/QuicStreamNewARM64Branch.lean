import Proofs.QuicStreamNewARM64Execute

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

def branchLog (p : Buffers) : List Event :=
  [⟨p.entry + 72, 4, []⟩]

structure Chosen (a : Invocation os) (s : State) (i : Nat) : Prop where
  control : Control a (reserve a.input.layout (original a) i) s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 76
  req : reg s 21 = (buffers a).offset
  base : reg s 22 = ptr (buffers a) a.input.layout.base.table
  output : wordAt (bytes s.mem) (outputCell (buffers a)) = BitVec.ofNat 64 (i * StreamAt.stride)

theorem exhausted_exit (e : Loaded load a) (k : Allocated a s)
    (pick : selected a.input.layout (original a) = none) :
    ∃ t, Runs a (branchLog (buffers a) ++ exitLog (buffers a)) s t ∧
      Done a (result a.input.layout (original a) (request a)) t := by
  have c := k.control
  have status : StreamNew.status a.input.layout (original a) = 1 := by
    rw [StreamNew.status,pick]; rfl
  have value := k.status
  rw [status] at value
  have r := site18 e (c.atPC k.pc)
  let u := {s with pc := s.pc + 160}
  have run : Runs a (branchLog (buffers a)) s u := by
    unfold opb5000500 at r
    rw [value] at r
    exact r
  have pc : u.pc = (buffers a).entry + BitVec.ofNat 64 232 := by
    change s.pc + 160 = _
    rw [k.pc,BitVec.add_assoc]
    rfl
  have ctl : Control a (afterAlloc a.input.layout (original a)) u :=
    ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩

  obtain ⟨t,ret,done⟩ := restore_exit e ctl pc k.status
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
  have r := site18 e (c.atPC k.pc)
  let u := {s with pc := s.pc + 4}
  have run : Runs a (branchLog (buffers a)) s u := by
    unfold opb5000500 at r
    rw [value] at r
    exact r
  have pc : u.pc = (buffers a).entry + BitVec.ofNat 64 76 := by
    change s.pc + 4 = _
    rw [k.pc,BitVec.add_assoc]
    rfl
  have ctl : Control a (reserve a.input.layout (original a) i) u :=
    ⟨c.frame,view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩
  exact ⟨u,run,⟨ctl,pc,k.req,k.base,
    k.output _ pick⟩⟩

end Quic.StreamNew.ARM64
