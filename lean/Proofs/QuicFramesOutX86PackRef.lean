import Proofs.QuicFramesOutX86CommitCursor
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFree.Registered (written)
variable {t : Cpu}

def packRefLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+981,4,[]⟩,
   ⟨b.entry+985,3,[]⟩]

theorem packRefScope (e : Loaded l a) : Scoped os.profile a.b (packRefLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 981)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 985)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem shiftFrame (x y : Val) (c o a : Bool) (f : Flags) :
    (Flags.shiftFlags .shl .q x y 48 c o a f).df = f.df := by rfl

private def shiftedState (s : Cpu) (o : Oracle) (f : Flags) (v : Address) : Cpu :=
  {s with oracle := o, flags := f, regs := {s.regs with rdx := v}, rip := s.rip+4}

private theorem shiftKeep (h : Active a s 981 n) (o : Oracle) (f : Flags) (v : Address)
    (df : f.df = s.flags.df) :
    let u := shiftedState s o f v
    Active a u 985 n ∧ u.mem = s.mem ∧ u.regs.rcx = s.regs.rcx ∧ u.regs.rdx = v := by
  intro u
  have pc : u.rip = a.b.entry+985 := by
    change s.rip+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have ambient : Quic.HeapFree.X86_64.ambient u = Quic.HeapFree.X86_64.ambient s := by
    simp only [Quic.HeapFree.X86_64.ambient,u,shiftedState,df]
  exact ⟨⟨h.frame,pc,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,
    df.trans h.direction,ambient.trans h.ambient⟩,rfl,rfl,rfl⟩

theorem shiftLength (e : Loaded l a) (h : Active a s 981 n)
    (left : s.regs.rcx = q.sent.toBitVec) (right : s.regs.rdx = sendWord a.b q) :
    ∃ t, Path engine os.profile a.b [⟨a.b.entry+981,4,[]⟩] s t ∧ Active a t 985 n ∧
      t.mem = s.mem ∧ t.regs.rcx = q.sent.toBitVec ∧ t.regs.rdx = sendWord a.b q <<< 48 := by
  have path := at_inst981 e h.frame h.live h.pc
  change Path engine os.profile a.b [⟨s.rip,4,[]⟩] s (inst981 s) at path
  rw [h.pc] at path
  let f := Flags.shiftFlags .shl .q s.regs.rdx (s.regs.rdx <<< 48) 48 s.undefBit.1
    s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags
  let u := shiftedState s s.undefBit.2.undefBit.2.undefBit.2.oracle f (s.regs.rdx <<< 48)
  change Path engine os.profile a.b _ s u at path
  have keep := shiftKeep h s.undefBit.2.undefBit.2.undefBit.2.oracle f
    (s.regs.rdx <<< 48) (shiftFrame _ _ _ _ _ _)
  exact ⟨u,path,keep.1,keep.2.1,keep.2.2.1.trans left,keep.2.2.2.trans
    (congrArg (fun v : Address => v <<< 48) right)⟩

theorem combineLength (e : Loaded l a) (h : Active a s 985 n)
    (left : s.regs.rcx = q.sent.toBitVec) (right : s.regs.rdx = sendWord a.b q <<< 48) :
    ∃ t, Path engine os.profile a.b [⟨a.b.entry+985,3,[]⟩] s t ∧ Active a t 988 n ∧
      t.mem = s.mem ∧ t.regs.rdx = refWord a.b q := by
  have path := at_inst985 e h.frame h.live h.pc
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s (inst985 s) at path
  rw [h.pc] at path
  have pc : (inst985 s).rip = a.b.entry+988 := by
    change s.rip+3 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have value : (inst985 s).regs.rdx = refWord a.b q := by
    change s.regs.rdx ||| s.regs.rcx = _
    rw [right,left]
    rfl
  exact ⟨inst985 s,path,⟨by unfold Framed;exact h.frame,pc,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,
    h.live,h.direction,h.ambient⟩,rfl,value⟩

theorem packRef (e : Loaded l a) (h : Active a s 981 n)
    (left : s.regs.rcx = q.sent.toBitVec) (right : s.regs.rdx = (sendWord a.b q)) :
    ∃ t, Path engine os.profile a.b (packRefLog os.profile a.b) s t ∧
      Active a t 988 n ∧ (bytes t.mem) = (bytes s.mem) ∧
      t.regs.rdx = refWord a.b q := by
  obtain ⟨u,r0,h1,m0,lo,hi⟩ := shiftLength e h left right
  obtain ⟨v,r1,h2,m1,value⟩ := combineLength e h1 lo hi
  exact ⟨v,r0.append r1,h2,congrArg bytes (m1.trans m0),value⟩

end Quic.FramesOut.X86_64
