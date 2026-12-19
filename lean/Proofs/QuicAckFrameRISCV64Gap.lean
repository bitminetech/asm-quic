import Proofs.QuicAckFrameRISCV64Back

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

open Quic.Put24.Contract (Profile)
variable {bs : List UInt8} {r : Interval}

variable {prev : Interval} {rs : List Interval}

def Cached (s : RAMMachine) (r : Interval) : Prop :=
  HasWord s 22 (number (span r))

theorem Cached.keep {off : Nat} (c : Cached s r) (h : Emitted l a k v off s t) :
    Cached t r :=
  (h.kept .x22 (by simp [ScratchRegister])).trans c

def gapLog (b : Buffers) (i : Nat) : List Event :=
  [⟨b.entry + 436,fetchWidth (address b.entry 436) 436,[(.read,rangeAt b i,8)]⟩,
   ⟨b.entry + 440,fetchWidth (address b.entry 440) 440,[]⟩,
   ⟨b.entry + 442,fetchWidth (address b.entry 442) 442,[(.read,rangeAt b (i+1),8)]⟩,
   ⟨b.entry + 446,fetchWidth (address b.entry 446) 446,[(.read,rangeAt b (i+1) + 8,8)]⟩,
   ⟨b.entry + 450,fetchWidth (address b.entry 450) 450,[]⟩,
   ⟨b.entry + 454,fetchWidth (address b.entry 454) 454,[]⟩,
   ⟨b.entry + 456,fetchWidth (address b.entry 456) 456,[]⟩]

theorem gapStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p174 : At (a := a) l s 436) (q : Accum a x i n bs s)
    (rem : Remaining x i prev (r::rs)) :
    ∃ t, Runs a (gapLog a.b i) s t ∧ Ready l a 4 (gap prev.low r) (x.start+bs.length) t ∧
      Accum a x (i+1) n bs t ∧ Cached t r := by
  have stable : Stable .linuxRV a.b (bytes a s) (original a) := q.cursor.stable
  have g := e.geometry
  have old := (rem.here.words h g stable).1
  obtain ⟨low,high⟩ := rem.next.here.words h g stable
  have height := rem.order.1
  have separation := rem.order.2.1

  have shift : rangeAt a.b i + sign_extend (m := 64) (16 : BitVec 12) = rangeAt a.b (i+1) := range_next _ _
  have neg : number prev.low - number r.high + sign_extend (m := 64) (-2 : BitVec 12) =
      number (gap prev.low r) := by
    rw [← gapNumber separation,BitVec.sub_eq_add_neg (number prev.low - number r.high)];rfl
  obtain ⟨r174,p175⟩ := one_load8 e p174 (by decide) (src := 19) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ q.cursor.slot (0) rfl (rangeAt a.b i) (BitVec.add_zero _)
    ⟨by decide,old.align,old.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have load174 := (mappedWord old.fit (s := s) rfl).trans old.value
  rw [load174] at r174 p175
  let u175 := regStep l.actualEntry 436 s 5 (number prev.low)
  change At (a := a) l u175 440 at p175
  have w174 : HasWord u175 5 (number prev.low) := word_set (validReg _ (by decide)) _
  have m175 : bytes a u175 = bytes a s := moveMem a s _ _ _ _
  obtain ⟨r175,p176⟩ := one_addi e p175 (by decide) (src := 19) (dst := 19)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (q.cursor.slot.regKeep (by decide)) (16) rfl
  rw [shift] at r175 p176
  let u176 := regStep l.actualEntry 440 u175 19 (rangeAt a.b (i+1))
  change At (a := a) l u176 442 at p176
  have w175 : HasWord u176 19 (rangeAt a.b (i+1)) := word_set (validReg _ (by decide)) _
  have m176 : bytes a u176 = bytes a s := (moveMem a u175 _ _ _ _).trans m175
  obtain ⟨r176,p177⟩ := one_load8 e p176 (by decide) (src := 19) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ w175 (0) rfl (rangeAt a.b (i+1)) (BitVec.add_zero _)
    ⟨by decide,low.align,low.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have load176 := (mappedWord low.fit m176).trans low.value
  rw [load176] at r176 p177
  let u177 := regStep l.actualEntry 442 u176 6 (number r.low)
  change At (a := a) l u177 446 at p177
  have w176 : HasWord u177 6 (number r.low) := word_set (validReg _ (by decide)) _
  have m177 : bytes a u177 = bytes a s := (moveMem a u176 _ _ _ _).trans m176
  obtain ⟨r177,p178⟩ := one_load8 e p177 (by decide) (src := 19) (dst := 7)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (w175.regKeep (by decide)) (8) rfl (rangeAt a.b (i+1) + 8) rfl
    ⟨by decide,high.align,high.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have load177 := (mappedWord high.fit m177).trans high.value
  rw [load177] at r177 p178
  let u178 := regStep l.actualEntry 446 u177 7 (number r.high)
  change At (a := a) l u178 450 at p178
  have w177 : HasWord u178 7 (number r.high) := word_set (validReg _ (by decide)) _
  have m178 : bytes a u178 = bytes a s := (moveMem a u177 _ _ _ _).trans m177
  obtain ⟨r178,p179⟩ := one_sub e p178 (by decide) (lhs := 5) (rhs := 7) (dst := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ _ (((w174.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) w177 rfl
  let u179 := regStep l.actualEntry 450 u178 11 (number prev.low - number r.high)
  change At (a := a) l u179 454 at p179
  have w178 : HasWord u179 11 (number prev.low - number r.high) := word_set (validReg _ (by decide)) _
  have m179 : bytes a u179 = bytes a s := (moveMem a u178 _ _ _ _).trans m178
  obtain ⟨r179,p180⟩ := one_addi e p179 (by decide) (src := 11) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ w178 (-2) rfl
  rw [neg] at r179 p180
  let u180 := regStep l.actualEntry 454 u179 11 (number (gap prev.low r))
  change At (a := a) l u180 456 at p180
  have w179 : HasWord u180 11 (number (gap prev.low r)) := word_set (validReg _ (by decide)) _
  have m180 : bytes a u180 = bytes a s := (moveMem a u179 _ _ _ _).trans m179
  obtain ⟨r180,p181⟩ := one_sub e p180 (by decide) (lhs := 7) (rhs := 6) (dst := 22)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ _ ((w177.regKeep (by decide)).regKeep (by decide)) (((w176.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) rfl
  rw [spanNumber height] at r180 p181
  let u181 := regStep l.actualEntry 456 u180 22 (number (span r))
  change At (a := a) l u181 460 at p181
  have w180 : HasWord u181 22 (number (span r)) := word_set (validReg _ (by decide)) _
  have m181 : bytes a u181 = bytes a s := (moveMem a u180 _ _ _ _).trans m180
  have see174 : reg s .x19 = rangeAt a.b i := by
    have eq : s.regs.get? .x19 = some (rangeAt a.b i) := q.cursor.slot
    simp [reg,eq]
  have see176 : reg u176 .x19 = rangeAt a.b (i+1) := by
    have eq : u176.regs.get? .x19 = some (rangeAt a.b (i+1)) := w175
    simp [reg,eq]
  have see177 : reg u177 .x19 = rangeAt a.b (i+1) := by
    have eq : u177.regs.get? .x19 = some (rangeAt a.b (i+1)) := (w175.regKeep (by decide))
    simp [reg,eq]
  have run := r174.append (r175.append (r176.append (r177.append (r178.append (r179.append (r180))))))
  simp only [observe,see174,see176,see177,address] at run
  have dst : HasWord u181 10 (dest a.b (x.start+bs.length)) := (((((((q.next.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  rw [gapLog,e.located.entry]
  refine ⟨u181,run,⟨p181,w179.regKeep (by decide),dst⟩,⟨⟨⟨by rw [m181];exact q.cursor.saved,
      by rw [m181];exact q.cursor.stable,
      (((((((q.cursor.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
      (((((((q.cursor.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
      (((((((q.cursor.request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
      (((((((q.cursor.answer.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,
    (((((w175.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),(((((((q.cursor.left.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,?_,dst⟩,w180⟩
  rw [m181];exact q.pkt

theorem gapScope (e : Loaded l a) (h : Inputs a.b (original a) x)
    (rem : Remaining x i prev (r::rs)) :
    Scoped .linuxRV a.b (gapLog a.b i) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  have old := (rem.here.words h g (s := original a) (fun _ _ => rfl)).1
  obtain ⟨low,high⟩ := rem.next.here.words h g (s := original a) (fun _ _ => rfl)
  unfold gapLog
  refine Scoped.cons (g.observed (d := 436) (w := (fetchWidth (address a.b.entry 436) 436)) (by rw [len];have := (fw 436).2; omega) (fw 436).1 (singleAccess (old.scope))) ?_
  refine Scoped.cons (g.observed (d := 440) (w := (fetchWidth (address a.b.entry 440) 440)) (by rw [len];have := (fw 440).2; omega) (fw 440).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 442) (w := (fetchWidth (address a.b.entry 442) 442)) (by rw [len];have := (fw 442).2; omega) (fw 442).1 (singleAccess (low.scope))) ?_
  refine Scoped.cons (g.observed (d := 446) (w := (fetchWidth (address a.b.entry 446) 446)) (by rw [len];have := (fw 446).2; omega) (fw 446).1 (singleAccess (high.scope))) ?_
  refine Scoped.cons (g.observed (d := 450) (w := (fetchWidth (address a.b.entry 450) 450)) (by rw [len];have := (fw 450).2; omega) (fw 450).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 454) (w := (fetchWidth (address a.b.entry 454) 454)) (by rw [len];have := (fw 454).2; omega) (fw 454).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 456) (w := (fetchWidth (address a.b.entry 456) 456)) (by rw [len];have := (fw 456).2; omega) (fw 456).1 noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.RISCV64
