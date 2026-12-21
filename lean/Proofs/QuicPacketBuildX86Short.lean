import Proofs.QuicPacketBuildLeading
import Proofs.QuicPacketBuildX86ShortSetup

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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

def shortBackLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+420,3,[]⟩,
   ⟨b.entry+423,5,[(.write,cell p b 8,8)]⟩]

theorem shortBackScope (e : Loaded l a) : Scoped os.profile a.b (shortBackLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 420)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 423)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 8,8)) (g.cellWrite (i := 8) (by cases os <;> decide)))) ?_
  exact .empty

structure NumberReady (a : Invocation os) (t : Cpu)
    (xs : List UInt8) (gap : Nat) : Prop where
  active : Active a t 428 a.b.cursor
  bytesSet : Leading os.profile a.b (bytes a.initial.mem) (bytes t.mem)
    ((8,a.b.atByte (xs.length+gap)) :: kept a) xs gap

def shortLog (p : Profile) (b : Buffers) :=
  shortSetupLog b ++ copyLog .short b (destMove b 1) ++ shortBackLog p b

theorem shortScope (e : Loaded l a) : Scoped os.profile a.b (shortLog os.profile a.b) :=
  ((shortSetupScope e).append (copyScope (j := .short) e (e.geometry.destRoom (n := 1) (by decide)))).append
    (shortBackScope e)

theorem shortCost {b : Buffers} (g : Geometry os.profile b) : (shortLog os.profile b).length ≤ 152 := by
  rw [shortLog,List.length_append,List.length_append]
  have h := copyCost .short b (destMove b 1)
  change _ ≤ 7*b.destinationSize+1 at h
  have : (shortSetupLog b).length = 8 := rfl
  have : (shortBackLog os.profile b).length = 2 := rfl
  have := g.cid
  omega

theorem shortPath (e : Loaded l a) (c : HeaderStart a s 389) :
    ∃ t, Path engine os.profile a.b (shortLog os.profile a.b) s t ∧
      NumberReady a t (shortBytes a.b (bytes a.initial.mem)) 0 := by
  have g := e.geometry
  obtain ⟨u,setup,ready⟩ := shortSetup e c
  obtain ⟨v,copy,h,put,dst⟩ := copyRun e ready (g.destRoom (by decide)) rfl
  let xs := shortBytes a.b (bytes a.initial.mem)
  let dest := a.b.atByte (xs.length+0)
  have loc : v.regs.rdi = dest := by
    rw [shortEnd a.b (bytes a.initial.mem)] at dst
    exact dst
  have slot : v.regs.rsp+8 = cell os.profile a.b 8 := by rw [h.sp];rfl
  have r0 := at_inst420 e h.frame h.live h.pc
  let z := inst420 v
  have pc : z.rip = a.b.entry+423 := by
    change v.rip+3 = _
    rw [h.pc,BitVec.add_assoc];rfl
  let t := inst423 z
  have r1 := at_inst423 (s := z) e h.frame h.live pc
  change Path engine os.profile a.b [⟨v.rip,3,[]⟩] v z at r0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨z.rip,5,[(.write,v.regs.rsp+8,8)]⟩] z t at r1
  rw [h.pc] at r0
  rw [pc,slot] at r1
  obtain ⟨fr,store⟩ := store_at e (s := v) h.frame (t := t) (w := dest)
    (g.cellWrite (i := 8) (by cases os <;> decide)) (by rw [← slot,← loc];rfl)
  have bank := put.push g (i := 8) (by cases os <;> decide) (by decide)
    (by simp [kept,dataSlots,saved]) store
  refine ⟨t,(setup.append copy).append (r0.append r1),
    ⟨fr,?_,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,bank.short g⟩
  change z.rip+5 = _
  rw [pc,BitVec.add_assoc];rfl

end Quic.PacketBuild.X86_64
