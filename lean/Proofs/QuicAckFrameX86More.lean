import Proofs.QuicAckFrameX86Gap

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.Put24.Contract (Profile)
variable {bs : List UInt8} {r : Interval}

variable {prev : Interval} {rs : List Interval}

noncomputable def pairLog (p : Profile) (b : Buffers) (i : Nat) (prev r : Interval) (off : Nat) :
    List (Observation CallLog) :=
  (gapLog b i).map Observation.step ++ emitLog p b 4 (gap prev.low r) off ++
    laterSpanFieldLog p b (i+1) r (off+(Varint.encodeList (gap prev.low r)).length)

theorem pairStep (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At a s 430) (q : Accum a x i n bs s)
    (rem : Remaining x i prev (r::rs))
    (fit : x.start + (bs ++ moreBytes prev (r::rs)).length ≤ 1184) :
    ∃ t, Route engine os.profile a.b (children a) (pairLog os.profile a.b i prev r (x.start+bs.length)) s t ∧
      At a t 594 ∧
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
  obtain ⟨t,f,pt,ct⟩ := laterSpanField e z h pw cw rem.next.here rem.order.1 fit2
  rw [List.length_append,← Nat.add_assoc] at f
  exact ⟨t,((Route.block path (gapScope e h rem)).append d).append f,pt,ct⟩

end Quic.AckFrame.X86_64
