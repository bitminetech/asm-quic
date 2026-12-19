import Proofs.QuicAckFrameRISCV64Count

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

structure Limited (a : Invocation) (x : Input) (s : RAMMachine) : Prop where
  core : Core a s
  view : SamePacket a.b (original a) (bytes a s)
  slot : HasWord s 19 (rangeAt a.b 0)
  start : HasWord s 5 (BitVec.ofNat 64 x.start)
  amount : HasWord s 21 (BitVec.ofNat 64 (selected x).length)

def limitLog (b : Buffers) (x : Input) : List Event :=
  ⟨b.entry + 64,fetchWidth (address b.entry 64) 64,[]⟩ :: (if x.rest.length ≤ available x then [] else [⟨b.entry + 68,fetchWidth (address b.entry 68) 68,[]⟩])

theorem limit (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p : At (a := a) l s 64) (q : Measured a x s) :
    ∃ t, Runs a (limitLog a.b x) s t ∧ At (a := a) l t 70 ∧ Limited a x t := by

  have cut := one_branch e p (lhs := 6) (rhs := 21) (target := 70) (by decide) .ge 6 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) q.capacity q.values rfl
    (pc_relative _ _ (by decide +kernel)) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,availableNat,restNat h.valid,decide_eq_true_eq] at cut
  by_cases fits : x.rest.length ≤ available x
  · simp only [if_pos fits] at cut
    obtain ⟨r,t⟩ := cut
    have m := jumpMem a s l.actualEntry 64 (address l.actualEntry 70)
    rw [limitLog,if_pos fits,e.located.entry]
    refine ⟨_,r,t,⟨?_,?_,q.core.sp.jump,q.core.state.jump,q.core.request.jump,q.core.answer.jump⟩,
      ?_,q.slot.jump,q.start.jump,?_⟩
    · rw [m];exact q.core.saved
    · rw [m];exact q.core.stable
    · rw [m];exact q.view
    · rw [selected_count,Nat.min_eq_right fits];exact q.values.jump
  · simp only [if_neg fits] at cut
    obtain ⟨r,p25⟩ := cut
    let u := skipStep l.actualEntry 64 s
    have w : HasWord u 6 (BitVec.ofNat 64 (available x)) := q.capacity.skip
    obtain ⟨d,t⟩ := one_add e p25 (by decide) (lhs := 0) (rhs := 6) (dst := 21)
      (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl w rfl
    rw [show (0 : Address) + BitVec.ofNat 64 (available x) = _ from BitVec.zero_add _] at d t
    let y := regStep l.actualEntry 68 u 21 (BitVec.ofNat 64 (available x))
    have m : bytes a y = bytes a s := (moveMem a u _ _ _ _).trans (skipMem a s _ _)
    rw [limitLog,if_neg fits,e.located.entry]
    refine ⟨y,r.append d,t,⟨?_,?_,q.core.sp.skip.regKeep (by decide),
      q.core.state.skip.regKeep (by decide),q.core.request.skip.regKeep (by decide),
      q.core.answer.skip.regKeep (by decide)⟩,?_,q.slot.skip.regKeep (by decide),
      q.start.skip.regKeep (by decide),?_⟩
    · rw [m];exact q.core.saved
    · rw [m];exact q.core.stable
    · rw [m];exact q.view
    · rw [selected_count,Nat.min_eq_left (by omega)]
      exact word_set (validReg _ (by decide)) _

theorem limitScope (e : Loaded l a) (x : Input) :
    Scoped .linuxRV a.b (limitLog a.b x) := by
  unfold limitLog
  split
  · have g := e.geometry
    have len : (a.b.code .linuxRV).size = 648 := by rfl

    have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
      unfold fetchWidth
      split <;> decide
    refine Scoped.cons (g.observed (d := 64) (w := (fetchWidth (address a.b.entry 64) 64)) (by rw [len];have := (fw 64).2; omega) (fw 64).1 noAccess) ?_
    exact Scoped.empty
  · have g := e.geometry
    have len : (a.b.code .linuxRV).size = 648 := by rfl

    have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
      unfold fetchWidth
      split <;> decide
    refine Scoped.cons (g.observed (d := 64) (w := (fetchWidth (address a.b.entry 64) 64)) (by rw [len];have := (fw 64).2; omega) (fw 64).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 68) (w := (fetchWidth (address a.b.entry 68) 68)) (by rw [len];have := (fw 68).2; omega) (fw 68).1 noAccess) ?_
    exact Scoped.empty

end Quic.AckFrame.RISCV64
