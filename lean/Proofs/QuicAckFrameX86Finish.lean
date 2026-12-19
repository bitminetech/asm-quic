import Proofs.QuicAckFrameX86Leave

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

def skipLog (b : Buffers) : List Event :=
  [⟨b.entry + 609,2,[]⟩]

def readyLog (b : Buffers) : List Event :=
  [⟨b.entry + 604,3,[]⟩,
   ⟨b.entry + 607,2,[]⟩]

theorem skipScope (e : Loaded l a) : Scoped os.profile a.b (skipLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  unfold skipLog
  refine Scoped.cons (g.observed (d := 609) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem readyScope (e : Loaded l a) : Scoped os.profile a.b (readyLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  unfold readyLog
  refine Scoped.cons (g.observed (d := 604) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 607) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem skipFrame (e : Loaded l a) (p153 : At a s 609) (c : Core a s) :
    ∃ t, Runs a (skipLog a.b ++ (answerLog a.b ++ exitLog a.b)) s t ∧
      Done 0 a (written (bytes s.mem) a.b.answer 0) t := by
  let u154 := op31c0 s
  have r153 := site153 e p153
  have p154 : At a u154 611 := by
    refine ⟨?_,p153.live,p153.frame⟩
    change s.rip + BitVec.ofNat 64 2 = _
    rw [p153.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have core : Core a u154 := by
    refine ⟨c.saved,c.sp,c.state,c.request,c.answer,c.ambient,c.r14,c.r15⟩
  obtain ⟨t,r,h⟩ := leave e p154 core 0 rfl
  simp only [observe,p153.pc] at r153
  exact ⟨t,r153.append r,h⟩

theorem finishFrame (e : Loaded l a) (p151 : At a s 604) {xs : List UInt8}
    (q : Accum a x i 0 xs s) :
    ∃ t, Runs a (readyLog a.b ++ (answerLog a.b ++ exitLog a.b)) s t ∧
      Done 0 a (written (bytes s.mem) a.b.answer (BitVec.ofNat 64 (x.start+xs.length))) t := by
  have c := q.cursor.toCore
  let u152 := op4c29e0 s
  have r151 := site151 e p151
  have p152 : At a u152 607 := by
    refine ⟨?_,p151.live,p151.frame⟩
    change s.rip + BitVec.ofNat 64 3 = _
    rw [p151.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u154 := opeb02 u152
  have jump : u152.rip + 2 + 2 = a.b.entry + BitVec.ofNat 64 611 := by
    rw [p152.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have p154 : At a u154 611 := ⟨jump,p152.live,p152.frame⟩
  have r152 := site152 e p152 (by rw [jump];exact canonicalAt e (by decide))
  have core : Core a u154 := by
    refine ⟨c.saved,c.sp,c.state,c.request,c.answer,c.ambient,c.r14,c.r15⟩
  have value : u154.regs.rax = BitVec.ofNat 64 (x.start+xs.length) := by
    change s.regs.rax - s.regs.r12 = _
    rw [q.next,c.state,dest]
    bv_omega
  obtain ⟨t,r,h⟩ := leave e p154 core _ value
  have run := r151.append r152
  simp only [observe,p151.pc,p152.pc] at run
  exact ⟨t,run.append r,h⟩

end Quic.AckFrame.X86_64
