import Proofs.QuicAckFrameRISCV64Scale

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
variable {bs : List UInt8}

def timeLog (b : Buffers) (x : Input) :=
  spaceLog b ++ (if x.space = 2 then elapsedLog b x ++ scaledLog b x else [])

theorem timeStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p : At (a := a) l s 158) (q : Accum a x 0 n bs s) :
    ∃ t, Runs a (timeLog a.b x) s t ∧ At (a := a) l t 202 ∧
      Accum a x 0 n bs t ∧ HasWord t 11 (number (delay x)) := by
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
    Scoped .linuxRV a.b (timeLog a.b x) := by
  unfold timeLog
  apply (spaceScope e h).append
  split
  · exact (elapsedScope e h).append (scaledScope e x)
  · exact Scoped.empty

def delayLog (b : Buffers) (x : Input) := timeLog b x

theorem delayStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p : At (a := a) l s 158) (q : Accum a x 0 n bs s) :
    ∃ t, Runs a (delayLog a.b x) s t ∧ Ready l a 1 (delay x) (x.start+bs.length) t ∧
      Accum a x 0 n bs t := by
  obtain ⟨u,r,pu,c,value⟩ := timeStep e h p q
  exact ⟨u,r,⟨pu,value,c.next⟩,c⟩

theorem delayScope (e : Loaded l a) (h : Inputs a.b (original a) x) :
    Scoped .linuxRV a.b (delayLog a.b x) :=
  timeScope e h

noncomputable def delayFieldLog (b : Buffers) (x : Input) (off : Nat) :
    List (Observation CallLog) :=
  (delayLog b x).map Observation.step ++ emitLog b 1 (delay x) off

theorem delayField (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At (a := a) l s 158) (q : Accum a x 0 n bs s)
    (fit : x.start + (bs ++ Varint.encodeList (delay x)).length ≤ 1184) :
    ∃ t, Route engine .linuxRV a.b (children a z) (delayFieldLog a.b x (x.start+bs.length)) s t ∧
      At (a := a) l t 274 ∧ Accum a x 0 n (bs ++ Varint.encodeList (delay x)) t := by
  obtain ⟨u,r,b,c⟩ := delayStep e h p q
  obtain ⟨t,d,pos,acc,_⟩ := advance e z c.cursor c.pkt b fit
  exact ⟨t,Route.append (Route.block r.path (delayScope e h)) d,pos,acc⟩

end Quic.AckFrame.RISCV64
