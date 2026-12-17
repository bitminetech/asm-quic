import Proofs.QuicStreamNewX86Execute

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

def branchLog (p : Buffers) : List Event :=
  [⟨p.entry + 64, 2, []⟩,
   ⟨p.entry + 66, 6, []⟩]

structure Chosen (a : Invocation os) (s : Cpu) (i : Nat) : Prop where
  control : Control a (reserve a.input.layout (original a) i) s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 72
  req : s.regs.rbp = (buffers a).offset
  base : s.regs.r13 = ptr (buffers a) a.input.layout.base.table
  conn : s.regs.rbx = BitVec.ofNat 64 a.input.layout.base.conn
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
  have p17 : At a s 64 := c.atPC k.pc
  let v := op85c0 s
  have p18 : At a v 66 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 2 = _
    rw [k.pc,BitVec.add_assoc]
    rfl
  have r := (site17 e p17).append (site18 e p18)
  have test : Cc.ne.eval v.flags = true := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags) = _
    rw [value]; rfl
  let u := {v with rip := (buffers a).entry + 255}
  have run : Runs a (branchLog (buffers a)) s u := by
    change Runs a ([observe s _] ++ [observe v _]) s (op0f85b7000000 v) at r
    unfold op0f85b7000000 at r
    rw [test] at r
    have dest : v.rip + 6+183 = (buffers a).entry + 255 := by
      rw [p18.pc]; bv_omega
    simp only [if_true,if_false,Bool.false_eq_true,Cpu.setRipChecked,dest,
      show canonical ((buffers a).entry + 255) = true from code_canonical e 255 (by decide)] at r
    simp only [observe,p17.pc,p18.pc,List.cons_append,List.nil_append] at r
    exact r
  have pc : u.rip = (buffers a).entry + BitVec.ofNat 64 255 := rfl
  have ctl : Control a (afterAlloc a.input.layout (original a)) u :=
    ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state⟩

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
  have p17 : At a s 64 := c.atPC k.pc
  let v := op85c0 s
  have p18 : At a v 66 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 2 = _
    rw [k.pc,BitVec.add_assoc]
    rfl
  have r := (site17 e p17).append (site18 e p18)
  have test : Cc.ne.eval v.flags = false := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags) = _
    rw [value]; rfl
  let u := {v with rip := (buffers a).entry + 72}
  have run : Runs a (branchLog (buffers a)) s u := by
    change Runs a ([observe s _] ++ [observe v _]) s (op0f85b7000000 v) at r
    unfold op0f85b7000000 at r
    rw [test] at r
    have dest : v.rip + 6 = (buffers a).entry + 72 := by
      rw [p18.pc]; bv_omega
    simp only [if_true,if_false,Bool.false_eq_true,Cpu.setRipChecked,dest,
      show canonical ((buffers a).entry + 72) = true from code_canonical e 72 (by decide)] at r
    simp only [observe,p17.pc,p18.pc,List.cons_append,List.nil_append] at r
    exact r
  have pc : u.rip = (buffers a).entry + BitVec.ofNat 64 72 := rfl
  have ctl : Control a (reserve a.input.layout (original a) i) u :=
    ⟨c.frame,view,c.spill,c.live,c.ambient,c.sp,c.state⟩
  exact ⟨u,run,⟨ctl,pc,k.req,k.base,k.conn,
    k.output _ pick⟩⟩

end Quic.StreamNew.X86_64
