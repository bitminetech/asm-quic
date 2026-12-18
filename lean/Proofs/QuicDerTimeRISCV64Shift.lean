import Proofs.QuicDerTimeRISCV64Sum

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {n : Nat}

structure Shifted (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  live : Live a s off
  shifted : HasWord s 18 (shiftedYear a.input n)
  month : HasWord s 19 ((value a.input n 1))
  day : HasWord s 20 ((value a.input n 2))
  clock : HasWord s 21 (clockWord a.input n)

def afterFebLog (b : Buffers) : List Event :=
  [⟨b.entry + 316,4,[]⟩,
   ⟨b.entry + 318,4,[]⟩]

theorem afterFeb (e : Loaded load a) (c : WithTime a s n 316) :
    ∃ t, Runs a (afterFebLog a.b) s t ∧ WithTime a t n (if 2 < (value a.input n 1).toNat then 324 else 322) := by
  have h := c.live
  have p : At (a := a) load s 316 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 5) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (2) rfl
  let u := regStep load.actualEntry 316 s 5 (2)
  change At (a := a) load u 318 at m
  have source : HasWord u 19 ((value a.input n 1)) := c.month.regKeep (by decide)
  have imm : HasWord u 5 ((2#64)) := word_set (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_bltu e m (by decide) (lhs := 5) (rhs := 19) (target := 324)
    6 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    imm source rfl (pc_relative _ _ rfl) (by decide)
  have cond : decide ((2#64).toNat < (value a.input n 1).toNat) = decide (2 < (value a.input n 1).toNat) := by rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,cond,decide_eq_true_eq] at q f
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (afterFebLog a.b) s (if 2 < (value a.input n 1).toNat then
      jumpStep load.actualEntry 318 u (address load.actualEntry 324) else skipStep load.actualEntry 318 u) := by
    unfold afterFebLog
    rw [e.link.current]
    exact path
  by_cases take : 2 < (value a.input n 1).toNat
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.year).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.month).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.day).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.clock).regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.year).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.month).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.day).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.clock).regKeep (by decide)) (by decide) (by decide)

theorem afterFebScope (e : Loaded load a) :
    Scoped .linuxRV a.b (afterFebLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 316) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 318) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def decrementLog (b : Buffers) : List Event :=
  [⟨b.entry + 322,2,[]⟩]

theorem decrement (e : Loaded load a) (c : WithTime a s n 322)
    (early : ¬ 2 < (value a.input n 1).toNat) :
    ∃ t, Runs a (decrementLog a.b) s t ∧ Shifted a t n 324 := by
  have h := c.live
  have p105 : At (a := a) load s 322 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  have lhs105 : HasWord s 18 (yearWord a.input n) := c.year
  obtain ⟨r105,p106⟩ := one_addi e p105 (by decide) (src := 18) (dst := 18)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs105 (-1) rfl
  have eq : yearWord a.input n + sign_extend (m := 64) (-1 : BitVec 12) = shiftedYear a.input n := by
    rw [shiftedYear,if_neg early,BitVec.sub_eq_add_neg];rfl
  rw [eq] at r105 p106
  let u106 := regStep load.actualEntry 322 s 18 (shiftedYear a.input n)
  change At (a := a) load u106 324 at p106
  have path := r105
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u106,?_,⟨?_,h.frame.mem p106.frame rfl,?_,h.bank,?_⟩,?_ ,?_ ,?_ ,?_ ⟩
  · unfold decrementLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact p106.pc
  · exact (h.stack).regKeep (by decide)
  · exact (h.out).regKeep (by decide)
  · exact word_set (n := 18) (validReg _ (by decide)) _
  · exact (c.month).regKeep (by decide)
  · exact (c.day).regKeep (by decide)
  · exact (c.clock).regKeep (by decide)

theorem decrementScope (e : Loaded load a) :
    Scoped .linuxRV a.b (decrementLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 322) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def shiftLog (b : Buffers) (x : Input) (n : Nat) : List Event :=
  afterFebLog b ++ (if 2 < (value x n 1).toNat then [] else decrementLog b)

theorem shiftYear (e : Loaded load a) (c : WithTime a s n 316) :
    ∃ t, Runs a (shiftLog a.b a.input n) s t ∧ Shifted a t n 324 := by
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
    Scoped .linuxRV a.b (shiftLog a.b a.input n) := by
  refine (afterFebScope e).append ?_
  split
  · exact Scoped.empty
  · exact decrementScope e

theorem shiftBound (b : Buffers) (x : Input) (n : Nat) :
    (shiftLog b x n).length ≤ 3 := by
  unfold shiftLog
  split <;> simp [afterFebLog,decrementLog]

end Quic.DerTime.RISCV64
