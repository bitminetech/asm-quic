import Proofs.QuicAckFramePair
import Proofs.QuicAckFrameRISCV64Amount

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
def firstSpanLog (b : Buffers) (i : Nat) : List Event :=
  [⟨b.entry + 348,fetchWidth (address b.entry 348) 348,[(.read,rangeAt b i,8)]⟩,
   ⟨b.entry + 352,fetchWidth (address b.entry 352) 352,[(.read,rangeAt b i + 8,8)]⟩,
   ⟨b.entry + 356,fetchWidth (address b.entry 356) 356,[]⟩]

theorem firstSpanStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p139 : At (a := a) l s 348) (q : Accum a x i n bs s)
    (found : Found x i r) (ok : r.low.val ≤ r.high.val) :
    ∃ t, Runs a (firstSpanLog a.b i) s t ∧ Ready l a 3 (span r) (x.start+bs.length) t ∧
      Accum a x i n bs t := by
  have stable : Stable .linuxRV a.b (bytes a s) (original a) := q.cursor.stable
  obtain ⟨lo,hi⟩ := found.words h e.geometry stable
  obtain ⟨r139,p140⟩ := one_load8 e p139 (by decide) (src := 19) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ q.cursor.slot (0) rfl (rangeAt a.b i) (BitVec.add_zero _)
    ⟨by decide,lo.align,lo.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have load139 := (mappedWord lo.fit (s := s) rfl).trans lo.value
  rw [load139] at r139 p140
  let u140 := regStep l.actualEntry 348 s 5 (number r.low)
  change At (a := a) l u140 352 at p140
  have w139 : HasWord u140 5 (number r.low) := word_set (validReg _ (by decide)) _
  have m140 : bytes a u140 = bytes a s := moveMem a s _ _ _ _
  obtain ⟨r140,p141⟩ := one_load8 e p140 (by decide) (src := 19) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (q.cursor.slot.regKeep (by decide)) (8) rfl (rangeAt a.b i + 8) rfl
    ⟨by decide,hi.align,hi.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have load140 := (mappedWord hi.fit m140).trans hi.value
  rw [load140] at r140 p141
  let u141 := regStep l.actualEntry 352 u140 6 (number r.high)
  change At (a := a) l u141 356 at p141
  have w140 : HasWord u141 6 (number r.high) := word_set (validReg _ (by decide)) _
  have m141 : bytes a u141 = bytes a s := (moveMem a u140 _ _ _ _).trans m140
  obtain ⟨r141,p142⟩ := one_sub e p141 (by decide) (lhs := 6) (rhs := 5) (dst := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ _ w140 (w139.regKeep (by decide)) rfl
  rw [spanNumber ok] at r141 p142
  let u142 := regStep l.actualEntry 356 u141 11 (number (span r))
  change At (a := a) l u142 360 at p142
  have w141 : HasWord u142 11 (number (span r)) := word_set (validReg _ (by decide)) _
  have m142 : bytes a u142 = bytes a s := (moveMem a u141 _ _ _ _).trans m141
  have f140 : Steady s u140 := (Steady.refl s).move (by simp [ScratchRegister,xreg])
  have f141 : Steady s u141 := f140.move (by simp [ScratchRegister,xreg])
  have f142 : Steady s u142 := f141.move (by simp [ScratchRegister,xreg])
  have see139 : reg s .x19 = rangeAt a.b i := by
    have eq : s.regs.get? .x19 = some (rangeAt a.b i) := q.cursor.slot
    simp [reg,eq]
  have see140 : reg u140 .x19 = rangeAt a.b i := by
    have eq : u140.regs.get? .x19 = some (rangeAt a.b i) := (q.cursor.slot.regKeep (by decide))
    simp [reg,eq]
  have run := r139.append (r140.append (r141))
  simp only [observe,see139,see140,address] at run
  have c := q.steady f142 m142 (((q.next.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  rw [firstSpanLog,e.located.entry]
  exact ⟨u142,run,⟨p142,w141,c.next⟩,c⟩

theorem firstSpanScope (e : Loaded l a) (h : Inputs a.b (original a) x) (found : Found x i r) :
    Scoped .linuxRV a.b (firstSpanLog a.b i) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  obtain ⟨lo,hi⟩ := found.words h g (s := original a) (fun _ _ => rfl)
  unfold firstSpanLog
  refine Scoped.cons (g.observed (d := 348) (w := (fetchWidth (address a.b.entry 348) 348)) (by rw [len];have := (fw 348).2; omega) (fw 348).1 (singleAccess (lo.scope))) ?_
  refine Scoped.cons (g.observed (d := 352) (w := (fetchWidth (address a.b.entry 352) 352)) (by rw [len];have := (fw 352).2; omega) (fw 352).1 (singleAccess (hi.scope))) ?_
  refine Scoped.cons (g.observed (d := 356) (w := (fetchWidth (address a.b.entry 356) 356)) (by rw [len];have := (fw 356).2; omega) (fw 356).1 noAccess) ?_
  exact Scoped.empty

noncomputable def firstSpanFieldLog (b : Buffers) (i : Nat) (r : Interval) (off : Nat) :
    List (Observation CallLog) :=
  (firstSpanLog b i).map Observation.step ++ emitLog b 3 (span r) off

theorem firstSpanField (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At (a := a) l s 348) (q : Accum a x i n bs s)
    (found : Found x i r) (ok : r.low.val ≤ r.high.val)
    (fit : x.start + (bs ++ Varint.encodeList (span r)).length ≤ 1184) :
    ∃ t, Route engine .linuxRV a.b (children a z) (firstSpanFieldLog a.b i r (x.start+bs.length)) s t ∧
      At (a := a) l t 432 ∧ Accum a x i n (bs ++ Varint.encodeList (span r)) t := by
  obtain ⟨u,r,b,c⟩ := firstSpanStep e h p q found ok
  obtain ⟨t,d,pos,acc,_⟩ := advance e z c.cursor c.pkt b fit
  exact ⟨t,Route.append (Route.block r.path (firstSpanScope e h found)) d,pos,acc⟩

end Quic.AckFrame.RISCV64
