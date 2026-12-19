import Proofs.QuicAckFrameRISCV64Space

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
def clockLog (b : Buffers) : List Event :=
  [⟨b.entry + 170,fetchWidth (address b.entry 170) 170,[(.read,b.request+8,8)]⟩,
   ⟨b.entry + 174,fetchWidth (address b.entry 174) 174,[(.read,b.space+32,8)]⟩,
   ⟨b.entry + 178,fetchWidth (address b.entry 178) 178,[]⟩,
   ⟨b.entry + 182,fetchWidth (address b.entry 182) 182,[]⟩]
def resetLog (b : Buffers) : List Event :=
  [⟨b.entry + 186,fetchWidth (address b.entry 186) 186,[]⟩]

def elapsedLog (b : Buffers) (x : Input) := clockLog b ++ (if x.received ≤ x.now then [] else resetLog b)

theorem elapsedStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p66 : At (a := a) l s 170) (q : Accum a x 0 n bs s) :
    ∃ t, Runs a (elapsedLog a.b x) s t ∧ At (a := a) l t 188 ∧
      Accum a x 0 n bs t ∧ HasWord t 11 (BitVec.ofNat 64 (elapsed x)) := by
  have stable : Stable .linuxRV a.b (bytes a s) (original a) := q.cursor.stable
  have g := e.geometry
  have clock := h.clockWord g stable
  have recv := h.receivedWord g stable

  have ptr : rangeAt a.b 0 + sign_extend (m := 64) (-48 : BitVec 12) = a.b.space+32 :=
    by rw [← receivedAddress,BitVec.sub_eq_add_neg];rfl
  obtain ⟨r66,p67⟩ := one_load8 e p66 (by decide) (src := 18) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ q.cursor.request (8) rfl (a.b.request+8) rfl
    ⟨by decide,clock.align,clock.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have load66 := (mappedWord clock.fit (s := s) rfl).trans clock.value
  rw [load66] at r66 p67
  let u67 := regStep l.actualEntry 170 s 5 (BitVec.ofNat 64 x.now)
  change At (a := a) l u67 174 at p67
  have w66 : HasWord u67 5 (BitVec.ofNat 64 x.now) := word_set (validReg _ (by decide)) _
  have m67 : bytes a u67 = bytes a s := moveMem a s _ _ _ _
  obtain ⟨r67,p68⟩ := one_load8 e p67 (by decide) (src := 19) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (q.cursor.slot.regKeep (by decide)) (-48) rfl (a.b.space+32) ptr
    ⟨by decide,recv.align,recv.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have load67 := (mappedWord recv.fit m67).trans recv.value
  rw [load67] at r67 p68
  let u68 := regStep l.actualEntry 174 u67 6 (BitVec.ofNat 64 x.received)
  change At (a := a) l u68 178 at p68
  have w67 : HasWord u68 6 (BitVec.ofNat 64 x.received) := word_set (validReg _ (by decide)) _
  have m68 : bytes a u68 = bytes a s := (moveMem a u67 _ _ _ _).trans m67
  obtain ⟨r68,p69⟩ := one_sub e p68 (by decide) (lhs := 5) (rhs := 6) (dst := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ _ (w66.regKeep (by decide)) w67 rfl
  let u69 := regStep l.actualEntry 178 u68 11 (BitVec.ofNat 64 x.now - BitVec.ofNat 64 x.received)
  change At (a := a) l u69 182 at p69
  have w68 : HasWord u69 11 (BitVec.ofNat 64 x.now - BitVec.ofNat 64 x.received) := word_set (validReg _ (by decide)) _
  have m69 : bytes a u69 = bytes a s := (moveMem a u68 _ _ _ _).trans m68
  have f67 : Steady s u67 := (Steady.refl s).move (by simp [ScratchRegister,xreg])
  have f68 : Steady s u68 := f67.move (by simp [ScratchRegister,xreg])
  have f69 : Steady s u69 := f68.move (by simp [ScratchRegister,xreg])
  have keep : Accum a x 0 n bs u69 := q.steady f69 m69 (((q.next.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have cut := one_branch e p69 (target := 188) (lhs := 5) (rhs := 6) (by decide) .ge 6 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    ((w66.regKeep (by decide)).regKeep (by decide)) (w67.regKeep (by decide)) rfl (pc_relative _ _ (by decide +kernel)) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,arrivalNat h.valid,clockNat h.valid,decide_eq_true_eq] at cut
  have see67 : reg u67 .x19 = rangeAt a.b 0 := by
    have eq : u67.regs.get? .x19 = some (rangeAt a.b 0) := (q.cursor.slot.regKeep (by decide))
    simp [reg,eq]
  have path := r66.append (r67.append (r68))
  simp only [observe,reg18 q.cursor.request,see67,receivedAddress] at path
  by_cases le : x.received ≤ x.now
  · simp only [if_pos le] at cut
    obtain ⟨r,p⟩ := cut
    rw [elapsedLog,if_pos le,List.append_nil,clockLog,e.located.entry]
    have result := w68
    rw [elapsedWord le] at result
    exact ⟨_,path.append r,p,keep.steady (Steady.refl _).jump (jumpMem a u69 _ _ _) keep.next.jump,result.jump⟩
  · simp only [if_neg le] at cut
    obtain ⟨r,p⟩ := cut
    obtain ⟨d,t⟩ := one_addi e p (src := 0) (dst := 11) (by decide) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
    rw [elapsedLog,if_neg le,elapsedZero le,clockLog,resetLog,e.located.entry]
    exact ⟨_,(path.append r).append d,t,keep.steady
      ((Steady.refl _).skip.move (by simp [ScratchRegister,xreg]))
      ((moveMem a _ _ _ _ _).trans (skipMem a u69 _ _))
      (keep.next.skip.regKeep (by decide)),word_set (validReg _ (by decide)) _⟩

theorem clockScope (e : Loaded l a) (h : Inputs a.b (original a) x) :
    Scoped .linuxRV a.b (clockLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  unfold clockLog
  refine Scoped.cons (g.observed (d := 170) (w := (fetchWidth (address a.b.entry 170) 170)) (by rw [len];have := (fw 170).2; omega) (fw 170).1 (singleAccess ((h.clockWord g (mem := original a) (fun _ _ => rfl)).scope))) ?_
  refine Scoped.cons (g.observed (d := 174) (w := (fetchWidth (address a.b.entry 174) 174)) (by rw [len];have := (fw 174).2; omega) (fw 174).1 (singleAccess ((h.receivedWord g (mem := original a) (fun _ _ => rfl)).scope))) ?_
  refine Scoped.cons (g.observed (d := 178) (w := (fetchWidth (address a.b.entry 178) 178)) (by rw [len];have := (fw 178).2; omega) (fw 178).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 182) (w := (fetchWidth (address a.b.entry 182) 182)) (by rw [len];have := (fw 182).2; omega) (fw 182).1 noAccess) ?_
  exact Scoped.empty

theorem resetScope (e : Loaded l a) : Scoped .linuxRV a.b (resetLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  unfold resetLog
  refine Scoped.cons (g.observed (d := 186) (w := (fetchWidth (address a.b.entry 186) 186)) (by rw [len];have := (fw 186).2; omega) (fw 186).1 noAccess) ?_
  exact Scoped.empty

theorem elapsedScope (e : Loaded l a) (h : Inputs a.b (original a) x) :
    Scoped .linuxRV a.b (elapsedLog a.b x) := by
  unfold elapsedLog
  apply (clockScope e h).append
  split
  · exact Scoped.empty
  · exact resetScope e

end Quic.AckFrame.RISCV64
