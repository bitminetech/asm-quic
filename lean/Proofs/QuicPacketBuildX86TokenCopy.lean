import Proofs.QuicPacketBuildX86TokenSetup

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

open Quic.StreamFrame.Registered (ByteWrite)

def tokenBackLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+355,3,[]⟩,
   ⟨b.entry+358,5,[(.write,cell p b 8,8)]⟩]

theorem tokenBackScope (e : Loaded l a) : Scoped os.profile a.b (tokenBackLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 355)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 358)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 8,8)) (g.cellWrite (i := 8) (by cases os <;> decide)))) ?_
  exact .empty

def tokenCopyLog (p : Profile) (b : Buffers) :=
  tokenTestLog p b ++ if retryCount b = 0 then [] else
    tokenSetupLog p b ++ copyLog .token b (tokenMove b) ++ tokenBackLog p b

theorem tokenCopyScope (e : Loaded l a) (ok : retryCount a.b ≤ retryBudget a.b) :
    Scoped os.profile a.b (tokenCopyLog os.profile a.b) := by
  refine (tokenTestScope e).append ?_
  split
  · exact .empty
  · exact ((tokenSetupScope e).append (copyScope (j := .token) e (e.geometry.tokenRoom ok))).append
      (tokenBackScope e)

theorem tokenCopyCost (p : Profile) (b : Buffers) (ok : retryCount b ≤ retryBudget b) :
    (tokenCopyLog p b).length ≤ 8140 := by
  have h := copyCost .token b (tokenMove b)
  have eq : (tokenMove b).count = retryCount b := rfl
  have : (tokenTestLog p b).length = 4 := rfl
  have : (tokenSetupLog p b).length = 5 := rfl
  have : (tokenBackLog p b).length = 2 := rfl
  unfold retryBudget at ok
  unfold tokenCopyLog
  split <;> simp only [List.length_append,List.length_nil] <;> omega

theorem tokenCopy (e : Loaded l a) (c : Sized a s) (ok : retryCount a.b ≤ retryBudget a.b) :
    ∃ t, Path engine os.profile a.b (tokenCopyLog os.profile a.b) s t ∧
      LengthReady a t (initialBytes a.b (bytes a.initial.mem)) := by
  obtain ⟨u,test,branch⟩ := tokenTest e c
  unfold tokenCopyLog
  by_cases z : retryCount a.b = 0
  · rw [if_pos z,List.append_nil]
    rw [if_pos z] at branch
    exact ⟨_,test,branch⟩
  rw [if_neg z] at branch
  rw [if_neg z]
  have g := e.geometry
  obtain ⟨w,setup,ready⟩ := tokenSetup e branch
  obtain ⟨v,copy,h,put,dst⟩ := copyRun e ready (g.tokenRoom ok) (sizedBytes_size _ _).symm
  rw [initialEnd a.b (bytes a.initial.mem)] at dst
  have loc : v.regs.rsp+8 = cell os.profile a.b 8 := by rw [h.sp];rfl
  let y := inst355 v
  let t := inst358 y
  have r0 := at_inst355 e h.frame h.live h.pc
  have p : y.rip = a.b.entry+358 := by
    change v.rip+3 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst358 (s := y) e h.frame h.live p
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨v.rip,3,[]⟩] v y at r0
  change Path engine os.profile a.b [⟨y.rip,5,[(.write,v.regs.rsp+8,8)]⟩] y t at r1
  rw [h.pc] at r0
  rw [p,loc] at r1
  obtain ⟨f,store⟩ := store_at e (s := v) h.frame (t := t) (w := a.b.atByte (initialBytes a.b (bytes a.initial.mem)).length)
    (g.cellWrite (i := 8) (by cases os <;> decide)) (by rw [← loc,← dst];rfl)
  have last := put.push g (i := 8) (by cases os <;> decide) (by decide)
    (by simp [kept,dataSlots,saved]) store
  have back : Path engine os.profile a.b (tokenBackLog os.profile a.b) v t := r0.append r1
  refine ⟨t,test.append ((setup.append copy).append back),⟨f,?_,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,last⟩
  change y.rip+5 = _
  rw [p,BitVec.add_assoc];rfl

end Quic.PacketBuild.X86_64
