import Proofs.QuicAckFrameX86Count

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

structure Limited (a : Invocation os) (x : Input) (s : Cpu) : Prop where
  core : Core a s
  view : SamePacket a.b (original a) (bytes s.mem)
  slot : s.regs.rbx = rangeAt a.b 0
  start : s.regs.rcx = (BitVec.ofNat 64 x.start)
  amount : s.regs.r8 = (BitVec.ofNat 64 (selected x).length)

def limitLog (b : Buffers) (x : Input) : List Event :=
  ⟨b.entry + 62,2,[]⟩ :: (if x.rest.length ≤ available x then [] else [⟨b.entry + 64,3,[]⟩])

theorem limit (e : Loaded l a) (_h : Inputs a.b (original a) x)
    (p : At a s 62) (q : Measured a x s) :
    ∃ t, Runs a (limitLog a.b x) s t ∧ At a t 67 ∧ Limited a x t := by
  have r := site19 e p
  simp only [observe,p.pc] at r
  unfold op7303 at r
  simp only [q.flag,decide_eq_true_eq] at r
  by_cases fits : x.rest.length ≤ available x
  · have addr : s.rip + 2 + 3 = a.b.entry + BitVec.ofNat 64 67 := by
      rw [p.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
    have canon : canonical (s.rip + 2 + 3) = true := by rw [addr];exact canonicalAt e (by decide)
    simp only [if_pos fits,Cpu.setRipChecked,canon,if_true] at r
    rw [limitLog,if_pos fits]
    refine ⟨_,r,⟨addr,p.live,p.frame⟩,⟨q.core.saved,q.core.sp,q.core.state,q.core.request,q.core.answer,q.core.ambient,q.core.r14,q.core.r15⟩,q.view,q.slot,q.start,?_⟩
    rw [selected_count,Nat.min_eq_right fits];exact q.values
  · rw [if_neg fits] at r
    let u := {s with rip := s.rip + 2}
    have pu : At a u 64 := by
      refine ⟨?_,p.live,p.frame⟩
      change s.rip + 2 = _
      rw [p.pc,BitVec.add_assoc];rfl
    have d := site20 e pu
    simp only [observe,pu.pc] at d
    rw [limitLog,if_neg fits]
    refine ⟨_,r.append d,⟨?_,p.live,p.frame⟩,⟨q.core.saved,q.core.sp,q.core.state,q.core.request,q.core.answer,q.core.ambient,q.core.r14,q.core.r15⟩,q.view,q.slot,q.start,?_⟩
    · change u.rip + 3 = _
      rw [pu.pc,BitVec.add_assoc];rfl
    · rw [selected_count,Nat.min_eq_left (by omega)]
      exact q.capacity

theorem limitScope (e : Loaded l a) (x : Input) :
    Scoped os.profile a.b (limitLog a.b x) := by
  unfold limitLog
  split
  · have g := e.geometry
    have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
    refine Scoped.cons (g.observed (d := 62) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · have g := e.geometry
    have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
    refine Scoped.cons (g.observed (d := 62) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 64) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty

end Quic.AckFrame.X86_64
