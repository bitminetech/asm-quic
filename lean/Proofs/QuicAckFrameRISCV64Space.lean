import Proofs.QuicAckFrameRISCV64Delay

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
def spaceLog (b : Buffers) : List Event :=
  [⟨b.entry + 158,fetchWidth (address b.entry 158) 158,[]⟩,
   ⟨b.entry + 160,fetchWidth (address b.entry 160) 160,[(.read,b.request+16,8)]⟩,
   ⟨b.entry + 164,fetchWidth (address b.entry 164) 164,[]⟩,
   ⟨b.entry + 166,fetchWidth (address b.entry 166) 166,[]⟩]

def timePC (x : Input) := if x.space = 2 then 170 else 202

theorem spaceStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p62 : At (a := a) l s 158) (q : Accum a x 0 n bs s) :
    ∃ t, Runs a (spaceLog a.b) s t ∧ At (a := a) l t (timePC x) ∧
      Accum a x 0 n bs t ∧ HasWord t 11 0 := by
  have w := h.spaceWord e.geometry q.cursor.stable
  obtain ⟨r62,p63⟩ := one_addi e p62 (by decide) (src := 0) (dst := 11)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (0) rfl
  let u63 := regStep l.actualEntry 158 s 11 (0)
  change At (a := a) l u63 160 at p63
  have w62 : HasWord u63 11 (0) := word_set (validReg _ (by decide)) _
  have m63 : bytes a u63 = bytes a s := moveMem a s _ _ _ _
  obtain ⟨r63,p64⟩ := one_load8 e p63 (by decide) (src := 18) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (q.cursor.request.regKeep (by decide)) (16) rfl (a.b.request+16) rfl
    ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have load63 := (mappedWord w.fit m63).trans w.value
  rw [load63] at r63 p64
  let u64 := regStep l.actualEntry 160 u63 5 (BitVec.ofNat 64 x.space)
  change At (a := a) l u64 164 at p64
  have w63 : HasWord u64 5 (BitVec.ofNat 64 x.space) := word_set (validReg _ (by decide)) _
  have m64 : bytes a u64 = bytes a s := (moveMem a u63 _ _ _ _).trans m63
  obtain ⟨r64,p65⟩ := one_addi e p64 (by decide) (src := 0) (dst := 6)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (2) rfl
  let u65 := regStep l.actualEntry 164 u64 6 (2)
  change At (a := a) l u65 166 at p65
  have w64 : HasWord u65 6 (2) := word_set (validReg _ (by decide)) _
  have m65 : bytes a u65 = bytes a s := (moveMem a u64 _ _ _ _).trans m64
  have f63 : Steady s u63 := (Steady.refl s).move (by simp [ScratchRegister,xreg])
  have f64 : Steady s u64 := f63.move (by simp [ScratchRegister,xreg])
  have f65 : Steady s u65 := f64.move (by simp [ScratchRegister,xreg])
  have id : HasWord u65 5 (BitVec.ofNat 64 x.space) := w63.regKeep (by decide)
  have zero : HasWord u65 11 0 := ((w62.regKeep (by decide)).regKeep (by decide))
  have keep : Accum a x 0 n bs u65 := q.steady f65 m65 (((q.next.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have cut := one_branch e p65 (target := 202) (lhs := 5) (rhs := 6) (by decide) .ne 36 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) id w64 rfl
    (pc_relative _ _ (by decide +kernel)) (by decide)
  have test : BitVec.ofNat 64 x.space ≠ (2 : Address) ↔ x.space ≠ 2 := by
    rw [Ne,← BitVec.toNat_inj,spaceNat h.valid];rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,test] at cut
  have see63 : reg u63 .x18 = a.b.request := by
    have eq : u63.regs.get? .x18 = some (a.b.request) := (q.cursor.request.regKeep (by decide))
    simp [reg,eq]
  have path := r62.append (r63.append r64)
  simp only [observe,see63] at path
  rw [spaceLog,e.located.entry]
  by_cases app : x.space = 2
  · rw [timePC,if_pos app]
    simp only [if_neg (show ¬ x.space ≠ 2 from fun ne => ne app)] at cut
    obtain ⟨r,p⟩ := cut
    exact ⟨_,path.append r,p,keep.steady (Steady.refl _).skip
      (skipMem a u65 _ _) keep.next.skip,zero.skip⟩
  · rw [timePC,if_neg app]
    simp only [if_pos app] at cut
    obtain ⟨r,p⟩ := cut
    exact ⟨_,path.append r,p,keep.steady (Steady.refl _).jump
      (jumpMem a u65 _ _ _) keep.next.jump,zero.jump⟩

theorem spaceScope (e : Loaded l a) (h : Inputs a.b (original a) x) :
    Scoped .linuxRV a.b (spaceLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  unfold spaceLog
  refine Scoped.cons (g.observed (d := 158) (w := (fetchWidth (address a.b.entry 158) 158)) (by rw [len];have := (fw 158).2; omega) (fw 158).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 160) (w := (fetchWidth (address a.b.entry 160) 160)) (by rw [len];have := (fw 160).2; omega) (fw 160).1 (singleAccess ((h.spaceWord e.geometry (mem := original a) (fun _ _ => rfl)).scope))) ?_
  refine Scoped.cons (g.observed (d := 164) (w := (fetchWidth (address a.b.entry 164) 164)) (by rw [len];have := (fw 164).2; omega) (fw 164).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 166) (w := (fetchWidth (address a.b.entry 166) 166)) (by rw [len];have := (fw 166).2; omega) (fw 166).1 noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.RISCV64
