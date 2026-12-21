import Proofs.QuicPacketBuildX86Staging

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

def saveTokenLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+243,5,[(.write,cell p b 16,8)]⟩,
   ⟨b.entry+248,3,[]⟩]

theorem saveTokenScope (e : Loaded l a) : Scoped os.profile a.b (saveTokenLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 243)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 16,8)) (g.cellWrite (i := 16) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 248)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def tokenSlots (a : Invocation os) := (16,BitVec.ofNat 64 (retryCount a.b)) :: kept a

theorem tokenRoom (a : Invocation os) : putRoom os.profile (tokenSlots a) := by
  cases os <;> simp [putRoom,tokenSlots,kept,dataSlots,saved,bodyStart,Quic.HeapAlloc.X86_64.OS.profile] <;> omega

structure SavedToken (a : Invocation os) (s : Cpu) : Prop where
  active : Active a s 251 a.b.cursor
  placed : Prefix os.profile a.b (bytes a.initial.mem) (bytes s.mem) (tokenSlots a)
    (longBytes a.b (bytes a.initial.mem))
  dst : s.regs.rdi = (longCursor a.b)
  num : s.regs.rsi = (VarField.retry.number a.b).toBitVec

theorem saveToken (e : Loaded l a) (c : Positioned a s 243)
    (ok : retryCount a.b ≤ retryBudget a.b)
    (count : s.regs.rsi = (BitVec.ofNat 64 (retryCount a.b))) :
    ∃ t, Path engine os.profile a.b (saveTokenLog os.profile a.b) s t ∧ SavedToken a t := by
  have g := e.geometry
  have h := c.active
  have num : s.regs.rsi = (VarField.retry.number a.b).toBitVec := by
    rw [VarField.exactNumber ok]
    exact count
  have loc : s.regs.rsp+16 = cell os.profile a.b 16 := by rw [h.sp];rfl
  let u := inst243 s
  have r0 := at_inst243 e h.frame h.live h.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp+16,8)]⟩] s u at r0
  rw [h.pc,loc] at r0
  obtain ⟨fr,store⟩ := store_at e h.frame (t := u) (w := BitVec.ofNat 64 (retryCount a.b))
    (g.cellWrite (i := 16) (by cases os <;> decide)) (by rw [← loc,← count];rfl)
  obtain ⟨v,put,bank⟩ := c.placed.written
  have after := bank.drop.push g (i := 16) (by cases os <;> decide) (by decide)
    (by simp [kept,dataSlots,saved]) store
  have p : u.rip = a.b.entry+248 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst248 e fr h.live p
  change Path engine os.profile a.b [⟨u.rip,3,[]⟩] u (inst248 u) at r1
  rw [p] at r1
  refine ⟨_,r0.append r1,⟨fr,?_,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,
    ⟨c.placed.fit,v,put,after⟩,c.dst,num⟩
  change u.rip+3 = _
  rw [p,BitVec.add_assoc];rfl

def encodedSlots (a : Invocation os) := putSaved os.profile (longCursor a.b) (tokenSlots a)

structure SizeReady (a : Invocation os) (t : Cpu) : Prop where
  active : Active a t 290 a.b.cursor
  placed : Prefix os.profile a.b (bytes a.initial.mem) (bytes t.mem) (encodedSlots a)
    (longBytes a.b (bytes a.initial.mem))
  current : Encoded os.profile a.b .retry (bytes t.mem)
  zero : t.regs.rax = 0

noncomputable def encodeLog (α : Type) (a : Invocation os) :=
  (stageRetryLog os.profile a.b).map Observation.step ++ fieldLog α os.profile a.b a.calls .retry

theorem encodeToken (e : Loaded l a) (z : PutImage a) (rest : Children Cpu)
    (c : SavedToken a s) :
    ∃ t, Route engine os.profile a.b (varintChildren a rest) (encodeLog rest.Log a) s t ∧
      SizeReady a t := by
  obtain ⟨m,put,bank⟩ := c.placed.written
  obtain ⟨u,path,step⟩ := stageRetry e c.active bank (tokenRoom a) c.dst c.num
  obtain ⟨t,ran,post⟩ := throughPut e z rest step
  exact ⟨t,Route.append (.block path (stageRetryScope e)) ran,
    post.active,⟨c.placed.fit,m,put,post.slots⟩,post.current,post.zero⟩

end Quic.PacketBuild.X86_64
