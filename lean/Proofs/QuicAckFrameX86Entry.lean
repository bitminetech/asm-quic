import Proofs.QuicAckFrameX86Test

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
def roomLog (b : Buffers) : List Event :=
  [⟨b.entry + 38,6,[]⟩]

def afterTest (x : Input) := if room x < 40 then 609 else 44

theorem roomBranch (e : Loaded l a) (p : At a s 38) (q : Tested a x s) :
    ∃ t, Runs a (roomLog a.b) s t ∧ At a t (afterTest x) ∧ Tested a x t := by
  have r := site13 e p
  refine ⟨op0f8235020000 s,?_,?_⟩
  · simp only [observe,p.pc] at r; exact r
  have changePC (pc : Address) (eq : pc = a.b.entry + BitVec.ofNat 64 (afterTest x)) :
      At a {s with rip := pc} (afterTest x) ∧ Tested a x {s with rip := pc} :=
    ⟨⟨eq,p.live,p.frame⟩,⟨⟨q.core.saved,q.core.sp,q.core.state,q.core.request,q.core.answer,
      q.core.ambient,q.core.r14,q.core.r15⟩,q.view,q.slot,q.space,q.start,q.roomEq,q.flag⟩⟩
  unfold op0f8235020000
  simp only [q.flag,decide_eq_true_eq]
  split

  next lt =>
    have addr : s.rip + 6 + 565 = a.b.entry + BitVec.ofNat 64 609 := by
      rw [p.pc,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    have canon : canonical (s.rip + 6 + 565) = true := by rw [addr];exact canonicalAt e (by decide)
    simp only [Cpu.setRipChecked,canon,if_true]
    apply changePC
    rw [afterTest,if_pos lt]
    exact addr
  next ge =>
    apply changePC
    rw [afterTest,if_neg ge,p.pc,BitVec.add_assoc]
    rfl

def entryLog (b : Buffers) := pushLog b ++ testLog b ++ roomLog b

theorem beginFrame (e : Loaded l a) (h : Inputs a.b (original a) x) :
    ∃ t, Runs a (entryLog a.b) a.initial t ∧ At a t (afterTest x) ∧ Tested a x t := by
  obtain ⟨u,r,q⟩ := push_all e
  obtain ⟨w,d,p,c⟩ := test e h q
  obtain ⟨t,f,y,g⟩ := roomBranch e p c
  exact ⟨t,(r.append d).append f,y,g⟩

end Quic.AckFrame.X86_64
