import Proofs.QuicAckFrameARM64Scale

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
variable {bs : List UInt8}

def timeLog (b : Buffers) (x : Input) :=
  spaceLog b ++ (if x.space = 2 then elapsedLog b x ++ scaledLog b x else [])

theorem timeStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p : At a s 172) (q : Accum a x 0 n bs s) :
    ∃ t, Runs a (timeLog a.b x) s t ∧ At a t 220 ∧
      Accum a x 0 n bs t ∧ reg t 1 = (number (delay x)) := by
  obtain ⟨u,r,pu,c,zero⟩ := spaceStep e h p q
  by_cases app : x.space = 2
  · rw [timePC,if_pos app] at pu
    rw [timeLog,if_pos app,delayApp app]
    obtain ⟨w,d,pw,b,value⟩ := elapsedStep e h pu c
    obtain ⟨t,f,pt,y,cap⟩ := scaleStep e h pw b value
    exact ⟨t,r.append (d.append f),pt,y,cap⟩
  · rw [timePC,if_neg app] at pu
    rw [timeLog,if_neg app,List.append_nil,delayEarly app]
    exact ⟨u,r,pu,c,zero⟩

theorem timeScope (e : Loaded l a) (h : Inputs a.b (original a) x) :
    Scoped os.profile a.b (timeLog a.b x) := by
  unfold timeLog
  apply (spaceScope e h).append
  split
  · exact (elapsedScope e h).append (scaledScope e x)
  · exact Scoped.empty

def delayLog (b : Buffers) (x : Input) := timeLog b x

theorem delayStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p : At a s 172) (q : Accum a x 0 n bs s) :
    ∃ t, Runs a (delayLog a.b x) s t ∧ Ready a 1 (delay x) (x.start+bs.length) t ∧
      Accum a x 0 n bs t := by
  obtain ⟨u,r,pu,c,value⟩ := timeStep e h p q
  exact ⟨u,r,⟨pu,value,c.next⟩,c⟩

theorem delayScope (e : Loaded l a) (h : Inputs a.b (original a) x) :
    Scoped os.profile a.b (delayLog a.b x) :=
  timeScope e h

noncomputable def delayFieldLog (p : Profile) (b : Buffers) (x : Input) (off : Nat) :
    List (Observation CallLog) :=
  (delayLog b x).map Observation.step ++ emitLog p b 1 (delay x) off

theorem delayField (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At a s 172) (q : Accum a x 0 n bs s)
    (fit : x.start + (bs ++ Varint.encodeList (delay x)).length ≤ 1184) :
    ∃ t, Route engine os.profile a.b (children a) (delayFieldLog os.profile a.b x (x.start+bs.length)) s t ∧
      At a t 292 ∧ Accum a x 0 n (bs ++ Varint.encodeList (delay x)) t := by
  obtain ⟨u,r,b,c⟩ := delayStep e h p q
  obtain ⟨t,d,pos,acc,_⟩ := advance e z c.cursor c.pkt b fit
  exact ⟨t,Route.append (Route.block r (delayScope e h)) d,pos,acc⟩

end Quic.AckFrame.ARM64
