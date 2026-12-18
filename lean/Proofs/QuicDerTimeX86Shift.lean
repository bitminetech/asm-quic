import Proofs.QuicDerTimeX86Sum

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {n : Nat}

structure Shifted (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  live : Live a s off
  shifted : s.regs.rbp = shiftedYear a.input n
  month : s.regs.r12 = (value a.input n 1)
  day : s.regs.r13 = (value a.input n 2)
  clock : wordAt (bytes s.mem) (frameBase a.b) = clockWord a.input n

def afterFebLog (b : Buffers) : List Event :=
  [⟨b.entry + 380,4,[]⟩,
   ⟨b.entry + 384,2,[]⟩]

theorem afterFeb (e : Loaded load a) (c : WithTime a s n 380) :
    ∃ t, Runs a (afterFebLog a.b) s t ∧ WithTime a t n (if 2 < (value a.input n 1).toNat then 389 else 386) := by
  have h := c.live
  have p := h.atPC
  let u97 := op4983fc02 s
  have r96 := site96 e p
  have p97 : At a u97 384 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site97 e p97
  have cond : Cc.a.eval u97.flags = decide (2 < (value a.input n 1).toNat) := by
    unfold u97 op4983fc02
    dsimp only
    rw [unsignedHi,c.month]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if 2 < (value a.input n 1).toNat then 389 else 386)
  let z := {u97 with rip := dest}
  have jump : op7703 u97 = z := by
    unfold op7703 z dest
    rw [cond,p97.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 384#64 + 2 + 3 = a.b.entry + BitVec.ofNat 64 389 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 389 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r96.append q
  simp only [observe,p.pc,p97.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨rfl,p97.live,p97.frame⟩,h.stack,h.bank,h.ambient⟩,c.year,c.month,c.day,c.clock⟩

theorem afterFebScope (e : Loaded load a) :
    Scoped os.profile a.b (afterFebLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 380) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 384) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def decrementLog (b : Buffers) : List Event :=
  [⟨b.entry + 386,3,[]⟩]

theorem decrement (e : Loaded load a) (c : WithTime a s n 386)
    (early : ¬ 2 < (value a.input n 1).toNat) :
    ∃ t, Runs a (decrementLog a.b) s t ∧ Shifted a t n 389 := by
  have h := c.live
  have p := h.atPC
  let u99 := op48ffcd s
  have r98 := site98 e p
  have p99 : At a u99 389 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r98
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  refine ⟨u99,run,⟨p99,h.stack,h.bank,h.ambient⟩,?_,c.month,c.day,c.clock⟩
  change s.regs.rbp-1 = _
  rw [c.year,shiftedYear,if_neg early]

theorem decrementScope (e : Loaded load a) :
    Scoped os.profile a.b (decrementLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 386) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def shiftLog (b : Buffers) (x : Input) (n : Nat) : List Event :=
  afterFebLog b ++ (if 2 < (value x n 1).toNat then [] else decrementLog b)

theorem shiftYear (e : Loaded load a) (c : WithTime a s n 380) :
    ∃ t, Runs a (shiftLog a.b a.input n) s t ∧ Shifted a t n 389 := by
  obtain ⟨u,r,h⟩ := afterFeb e c
  unfold shiftLog
  by_cases late : 2 < (value a.input n 1).toNat
  · rw [if_pos late] at h ⊢
    rw [List.append_nil]
    refine ⟨u,r,h.live,?_,h.month,h.day,h.clock⟩
    rw [shiftedYear,if_pos late];exact h.year
  rw [if_neg late] at h ⊢
  obtain ⟨t,q,v⟩ := decrement e h late
  exact ⟨t,r.append q,v⟩

theorem shiftScope (e : Loaded load a) (n : Nat) :
    Scoped os.profile a.b (shiftLog a.b a.input n) := by
  refine (afterFebScope e).append ?_
  split
  · exact Scoped.empty
  · exact decrementScope e

theorem shiftBound (b : Buffers) (x : Input) (n : Nat) :
    (shiftLog b x n).length ≤ 3 := by
  unfold shiftLog
  split <;> simp [afterFebLog,decrementLog]

end Quic.DerTime.X86_64
