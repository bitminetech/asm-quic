import Proofs.QuicDerTimeARM64Sum

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {n : Nat}

structure Shifted (a : Invocation os) (s : State) (n off : Nat) : Prop where
  live : Live a s off
  shifted : reg s 20 = shiftedYear a.input n
  month : reg s 21 = (value a.input n 1)
  day : reg s 22 = (value a.input n 2)
  clock : reg s 23 = clockWord a.input n

def shiftLog (b : Buffers) (x : Input) (n : Nat) : List Event :=
  [⟨b.entry + 368,4,[]⟩,
   ⟨b.entry + 372,4,[]⟩,
   ⟨b.entry + 376,4,[]⟩]

theorem shiftYear (e : Loaded load a) (c : WithTime a s n 368) :
    ∃ t, Runs a (shiftLog a.b a.input n) s t ∧ Shifted a t n 380 := by
  have h := c.live
  have p := h.atPC
  let u93 := opf1000abf s
  have r92 := site92 e p
  have p93 : At a u93 372 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u94 := op9a9f87e9 u93
  have r93 := site93 e p93
  have p94 : At a u94 376 := by
    refine ⟨?_,p93.live,p93.frame⟩
    change u93.pc + 4 = _
    rw [p93.pc,BitVec.add_assoc]
    rfl
  let u95 := opcb090294 u94
  have r94 := site94 e p94
  have p95 : At a u95 380 := by
    refine ⟨?_,p94.live,p94.frame⟩
    change u94.pc + 4 = _
    rw [p94.pc,BitVec.add_assoc]
    rfl
  have run := r92.append (r93.append (r94))
  refine ⟨u95,run,⟨⟨p95.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,?_,c.month,c.day,c.clock⟩
  change reg s 20 - (if ConditionHolds .HI (AddWithCarry64 (reg s 21) (~~~2#64) true).2 then 0 else 1) = _
  rw [unsignedHi,c.month,c.year,shiftedYear]
  simp only [decide_eq_true_eq,show (2#64).toNat = 2 by rfl]
  split
  · exact BitVec.sub_zero _
  · rfl

theorem shiftScope (e : Loaded load a) (n : Nat) :
    Scoped os.profile a.b (shiftLog a.b a.input n) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 368) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 372) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 376) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


theorem shiftBound (b : Buffers) (x : Input) (n : Nat) :
    (shiftLog b x n).length ≤ 3 := by
  exact Nat.le_refl _

end Quic.DerTime.ARM64
