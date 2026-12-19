import Proofs.QuicAckFrameRISCV64Gap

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
def laterSpanLog (b : Buffers) (_i : Nat) : List Event :=
  [⟨b.entry + 532,fetchWidth (address b.entry 532) 532,[]⟩]

theorem laterSpanStep (e : Loaded l a) (_h : Inputs a.b (original a) x)
    (p212 : At (a := a) l s 532) (q : Accum a x i n bs s)
    (cache : Cached s r) :
    ∃ t, Runs a (laterSpanLog a.b i) s t ∧ Ready l a 5 (span r) (x.start+bs.length) t ∧
      Accum a x i n bs t := by
  have cached : HasWord s 22 (number (span r)) := cache
  obtain ⟨r212,p213⟩ := one_add e p212 (by decide) (lhs := 0) (rhs := 22) (dst := 11)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 _ rfl cached rfl
  rw [show (0 : Address) + (number (span r)) = number (span r) from BitVec.zero_add _] at r212 p213
  let u213 := regStep l.actualEntry 532 s 11 (number (span r))
  change At (a := a) l u213 534 at p213
  have w212 : HasWord u213 11 (number (span r)) := word_set (validReg _ (by decide)) _
  have m213 : bytes a u213 = bytes a s := moveMem a s _ _ _ _
  have f213 : Steady s u213 := (Steady.refl s).move (by simp [ScratchRegister,xreg])

  have c := q.steady f213 m213 (q.next.regKeep (by decide))
  rw [laterSpanLog,e.located.entry]
  exact ⟨u213,r212,⟨p213,w212,c.next⟩,c⟩

theorem laterSpanScope (e : Loaded l a) (i : Nat) :
    Scoped .linuxRV a.b (laterSpanLog a.b i) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  unfold laterSpanLog
  refine Scoped.cons (g.observed (d := 532) (w := (fetchWidth (address a.b.entry 532) 532)) (by rw [len];have := (fw 532).2; omega) (fw 532).1 noAccess) ?_
  exact Scoped.empty

noncomputable def laterSpanFieldLog (b : Buffers) (i : Nat) (r : Interval) (off : Nat) :
    List (Observation CallLog) :=
  (laterSpanLog b i).map Observation.step ++ emitLog b 5 (span r) off

theorem laterSpanField (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At (a := a) l s 532) (q : Accum a x i n bs s)
    (cache : Cached s r)
    (fit : x.start + (bs ++ Varint.encodeList (span r)).length ≤ 1184) :
    ∃ t, Route engine .linuxRV a.b (children a z) (laterSpanFieldLog a.b i r (x.start+bs.length)) s t ∧
      At (a := a) l t 606 ∧ Accum a x i n (bs ++ Varint.encodeList (span r)) t := by
  obtain ⟨u,r,b,c⟩ := laterSpanStep e h p q cache
  obtain ⟨t,d,pos,acc,_⟩ := advance e z c.cursor c.pkt b fit
  exact ⟨t,Route.append (Route.block r.path (laterSpanScope e i)) d,pos,acc⟩

noncomputable def pairLog (b : Buffers) (i : Nat) (prev r : Interval) (off : Nat) :
    List (Observation CallLog) :=
  (gapLog b i).map Observation.step ++ emitLog b 4 (gap prev.low r) off ++
    laterSpanFieldLog b (i+1) r (off+(Varint.encodeList (gap prev.low r)).length)

theorem pairStep (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At (a := a) l s 436) (q : Accum a x i n bs s)
    (rem : Remaining x i prev (r::rs))
    (fit : x.start + (bs ++ moreBytes prev (r::rs)).length ≤ 1184) :
    ∃ t, Route engine .linuxRV a.b (children a z) (pairLog a.b i prev r (x.start+bs.length)) s t ∧
      At (a := a) l t 606 ∧
      Accum a x (i+1) n (bs ++ Varint.encodeList (gap prev.low r) ++ Varint.encodeList (span r)) t := by
  have space := fit
  rw [more_cons] at space
  simp only [List.length_append] at space
  obtain ⟨u,path,b,c,cache⟩ := gapStep e h p q rem
  have fit1 : x.start + (bs ++ Varint.encodeList (gap prev.low r)).length ≤ 1184 := by
    rw [List.length_append];omega
  obtain ⟨w,d,pw,cw,em⟩ := advance e z c.cursor c.pkt b fit1
  have fit2 : x.start + (bs ++ Varint.encodeList (gap prev.low r) ++ Varint.encodeList (span r)).length ≤ 1184 := by
    simp only [List.length_append];omega
  obtain ⟨t,f,pt,ct⟩ := laterSpanField e z h pw cw (cache.keep em) fit2
  rw [List.length_append,← Nat.add_assoc] at f
  exact ⟨t,((Route.block path.path (gapScope e h rem)).append d).append f,pt,ct⟩

end Quic.AckFrame.RISCV64
