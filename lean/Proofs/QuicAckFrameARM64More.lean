import Proofs.QuicAckFrameARM64Gap

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.Put24.Contract (Profile)
variable {bs : List UInt8} {r : Interval}

variable {prev : Interval} {rs : List Interval}
def laterSpanLog (b : Buffers) (_i : Nat) : List Event :=
  [⟨b.entry + 544,4,[]⟩]

theorem laterSpanStep (e : Loaded l a) (_h : Inputs a.b (original a) x)
    (p136 : At a s 544) (q : Accum a x i n bs s)
    (cache : Cached s r) :
    ∃ t, Runs a (laterSpanLog a.b i) s t ∧ Ready a 5 (span r) (x.start+bs.length) t ∧
      Accum a x i n bs t := by
  let u137 := opaa1803e1 s
  have r136 := site136 e p136
  have p137 : At a u137 548 := by
    refine ⟨?_,p136.live,p136.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p136.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  exact ⟨u137,r136,⟨p137,cache,q.next⟩,q.same rfl rfl rfl rfl (by
    intro j hi
    change (s.regs.write 1 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 1 by bv_omega)])⟩

theorem laterSpanScope (e : Loaded l a) (i : Nat) :
    Scoped os.profile a.b (laterSpanLog a.b i) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold laterSpanLog
  refine Scoped.cons (g.observed (d := 544) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

noncomputable def laterSpanFieldLog (p : Profile) (b : Buffers) (i : Nat) (r : Interval) (off : Nat) :
    List (Observation CallLog) :=
  (laterSpanLog b i).map Observation.step ++ emitLog p b 5 (span r) off

theorem laterSpanField (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At a s 544) (q : Accum a x i n bs s)
    (cache : Cached s r)
    (fit : x.start + (bs ++ Varint.encodeList (span r)).length ≤ 1184) :
    ∃ t, Route engine os.profile a.b (children a) (laterSpanFieldLog os.profile a.b i r (x.start+bs.length)) s t ∧
      At a t 620 ∧ Accum a x i n (bs ++ Varint.encodeList (span r)) t := by
  obtain ⟨u,r,b,c⟩ := laterSpanStep e h p q cache
  obtain ⟨t,d,pos,acc,_⟩ := advance e z c.cursor c.pkt b fit
  exact ⟨t,Route.append (Route.block r (laterSpanScope e i)) d,pos,acc⟩

noncomputable def pairLog (p : Profile) (b : Buffers) (i : Nat) (prev r : Interval) (off : Nat) :
    List (Observation CallLog) :=
  (gapLog b i).map Observation.step ++ emitLog p b 4 (gap prev.low r) off ++
    laterSpanFieldLog p b (i+1) r (off+(Varint.encodeList (gap prev.low r)).length)

theorem pairStep (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At a s 452) (q : Accum a x i n bs s)
    (rem : Remaining x i prev (r::rs))
    (fit : x.start + (bs ++ moreBytes prev (r::rs)).length ≤ 1184) :
    ∃ t, Route engine os.profile a.b (children a) (pairLog os.profile a.b i prev r (x.start+bs.length)) s t ∧
      At a t 620 ∧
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
  exact ⟨t,((Route.block path (gapScope e h rem)).append d).append f,pt,ct⟩

end Quic.AckFrame.ARM64
