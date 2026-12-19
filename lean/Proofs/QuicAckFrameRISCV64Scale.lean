import Proofs.QuicAckFrameRISCV64Elapsed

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

variable {bs : List UInt8}
def scaleLog (b : Buffers) : List Event :=
  [⟨b.entry + 188,fetchWidth (address b.entry 188) 188,[]⟩,
   ⟨b.entry + 190,fetchWidth (address b.entry 190) 190,[]⟩,
   ⟨b.entry + 194,fetchWidth (address b.entry 194) 194,[]⟩,
   ⟨b.entry + 196,fetchWidth (address b.entry 196) 196,[]⟩]
def capLog (b : Buffers) : List Event :=
  [⟨b.entry + 200,fetchWidth (address b.entry 200) 200,[]⟩]

def scaledLog (b : Buffers) (x : Input) :=
  scaleLog b ++ (if scaled x ≤ 1073741823 then [] else capLog b)

theorem scaleStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p71 : At (a := a) l s 188) (q : Accum a x 0 n bs s)
    (arg : HasWord s 11 (BitVec.ofNat 64 (elapsed x))) :
    ∃ t, Runs a (scaledLog a.b x) s t ∧ At (a := a) l t 202 ∧
      Accum a x 0 n bs t ∧ HasWord t 11 (BitVec.ofNat 64 (limited x)) := by
  have bound : (1073741823 : Address).toNat = 1073741823 := rfl

  have shift : BitVec.ofNat 64 (elapsed x) >>> (3 : BitVec 6).toNat = BitVec.ofNat 64 (scaled x) :=
    scaledWord h.valid
  obtain ⟨r71,p72⟩ := one_srli e p71 (by decide) (src := 11) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ arg (3) rfl
  rw [shift] at r71 p72
  let u72 := regStep l.actualEntry 188 s 11 (BitVec.ofNat 64 (scaled x))
  change At (a := a) l u72 190 at p72
  have w71 : HasWord u72 11 (BitVec.ofNat 64 (scaled x)) := word_set (validReg _ (by decide)) _
  have m72 : bytes a u72 = bytes a s := moveMem a s _ _ _ _

  obtain ⟨r72,p73⟩ := one_lui e p72
  let u73 := regStep l.actualEntry 190 u72 5 1073741824
  have w72 : HasWord u73 5 1073741824 := word_set (validReg _ (by decide)) _
  have m73 : bytes a u73 = bytes a s := (moveMem a u72 _ _ _ _).trans m72
  obtain ⟨r73,p74⟩ := one_addi e p73 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ w72 (-1) rfl
  let u74 := regStep l.actualEntry 194 u73 5 (1073741823)
  change At (a := a) l u74 196 at p74
  have w73 : HasWord u74 5 (1073741823) := word_set (validReg _ (by decide)) _
  have m74 : bytes a u74 = bytes a u73 := moveMem a u73 _ _ _ _
  have f72 : Steady s u72 := (Steady.refl s).move (by simp [ScratchRegister,xreg])
  have f73 : Steady s u73 := f72.move (by simp [ScratchRegister,xreg])
  have f74 : Steady s u74 := f73.move (by simp [ScratchRegister,xreg])
  have keep := q.steady f74 (m74.trans m73) (((q.next.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have value : HasWord u74 11 (BitVec.ofNat 64 (scaled x)) := ((w71.regKeep (by decide)).regKeep (by decide))
  have cut := one_branch e p74 (target := 202) (lhs := 5) (rhs := 11) (by decide) .ge 6 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) w73 value rfl
    (pc_relative _ _ (by decide +kernel)) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,scaledNat h.valid,bound,decide_eq_true_eq] at cut
  have path := r71.append (r72.append (r73))
  by_cases le : scaled x ≤ 1073741823
  · simp only [if_pos le] at cut
    obtain ⟨r,p⟩ := cut
    rw [scaledLog,if_pos le,List.append_nil,scaleLog,e.located.entry,limited,Nat.min_eq_left le]
    exact ⟨_,path.append r,p,keep.steady (Steady.refl _).jump (jumpMem a u74 _ _ _) keep.next.jump,value.jump⟩
  · simp only [if_neg le] at cut
    obtain ⟨r,p⟩ := cut
    obtain ⟨d,t⟩ := one_add e p (lhs := 0) (rhs := 5) (dst := 11) (by decide)
      (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl w73.skip rfl
    rw [scaledLog,if_neg le,limited,Nat.min_eq_right (by omega),scaleLog,capLog,e.located.entry]
    exact ⟨_,(path.append r).append d,t,keep.steady
      ((Steady.refl _).skip.move (by simp [ScratchRegister,xreg]))
      ((moveMem a _ _ _ _ _).trans (skipMem a u74 _ _))
      (keep.next.skip.regKeep (by decide)),word_set (validReg _ (by decide)) _⟩

theorem scaleScope (e : Loaded l a) : Scoped .linuxRV a.b (scaleLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  unfold scaleLog
  refine Scoped.cons (g.observed (d := 188) (w := (fetchWidth (address a.b.entry 188) 188)) (by rw [len];have := (fw 188).2; omega) (fw 188).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 190) (w := (fetchWidth (address a.b.entry 190) 190)) (by rw [len];have := (fw 190).2; omega) (fw 190).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 194) (w := (fetchWidth (address a.b.entry 194) 194)) (by rw [len];have := (fw 194).2; omega) (fw 194).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 196) (w := (fetchWidth (address a.b.entry 196) 196)) (by rw [len];have := (fw 196).2; omega) (fw 196).1 noAccess) ?_
  exact Scoped.empty

theorem capScope (e : Loaded l a) : Scoped .linuxRV a.b (capLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  unfold capLog
  refine Scoped.cons (g.observed (d := 200) (w := (fetchWidth (address a.b.entry 200) 200)) (by rw [len];have := (fw 200).2; omega) (fw 200).1 noAccess) ?_
  exact Scoped.empty

theorem scaledScope (e : Loaded l a) (x : Input) :
    Scoped .linuxRV a.b (scaledLog a.b x) := by
  unfold scaledLog
  apply (scaleScope e).append
  split
  · exact Scoped.empty
  · exact capScope e

end Quic.AckFrame.RISCV64
