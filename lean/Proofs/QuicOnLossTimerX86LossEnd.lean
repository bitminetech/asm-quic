import Proofs.QuicOnLossTimerX86TidyWalk
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {m : Bytes} {x : DetectLoss.Expected.Input}
variable {c : Children Cpu} {d : DetectLog → c.Log} {y : TidyLog → c.Log} {w : TimerEvents → c.Log}

def lossLog (d : DetectLog → c.Log) (y : TidyLog → c.Log) (w : TimerEvents → c.Log)
    (b : Buffers) (de : DetectLog) (ty : TidyLog) (te : TimerEvents) :=
  (detectLog (c := c) d b de ++ tidyLog (c := c) y b ty) ++
    (lossRearmLog (c := c) w b te ++ (exitLog b).map Observation.step)

structure LossResult (a : Invocation os) (z : DetectEnv a) (q : Space) (x : DetectLoss.Expected.Input)
    (r : Ring) (m : Bytes) (de : DetectLog) (te : TimerEvents) : Prop where
  detect : DetectTrace z q x r de
  effect : DetectLoss.Registered.Effect a.b.extent a.b.conn x
    (nodeData a.b (original a)) (nodeData a.b m)
  ring : RingShape a.b r x.occupied.length (nodeData a.b m)
  bounded : (tidyTrace a.b r x.occupied.length m os.profile).length ≤ 13*x.occupied.length + 15
  timer : TimerEventsFor a .loss (trimmedState a.b r x.occupied.length m) te

theorem endLoss (e : Loaded load a) {u : TimerPlacement a.calls .loss}
    (env : TimerEnv a u) (links : SupportsTimer a c w) (entry : canonical (a.b.child .timer) = true)
    (h : Updated a s 139 m) :
    ∃ es t, TimerEventsFor a .loss m es ∧
      Walk a c (lossRearmLog (c := c) w a.b es ++ (exitLog a.b).map Observation.step) s t ∧
      Done 0 a (rearmed a.b m) t := by
  obtain ⟨es,v,log,path,tail⟩ := lossRearm e env links entry h
  obtain ⟨t,last,done⟩ := tail.finish (c := c) e
  exact ⟨es,t,log,path.append last,done⟩

theorem fullLoss (e : Loaded load a) (z : DetectEnv a) (dl : SupportsDetect a z c d)
    (tz : TidyEnv a) (tl : SupportsTidy a c y)
    {u : TimerPlacement a.calls .loss} (env : TimerEnv a u) (links : SupportsTimer a c w) (entry : canonical (a.b.child .timer) = true)
    (data : LossInput os.profile a.b q x r (original a))
    (h : Scan a s 88 3 (some q)) :
    ∃ m de te t, LossResult a z q x r m de te ∧
      Walk a c (lossLog (c := c) d y w a.b de (tidyTrace a.b r x.occupied.length m os.profile) te) s t ∧
      Done 0 a (rearmed a.b (trimmedState a.b r x.occupied.length m)) t := by
  obtain ⟨de,v,detect,first,detected,effect⟩ := callDetector e z dl data h
  obtain ⟨j,path,bound,tidied⟩ := callTidy e tz tl detected
  obtain ⟨te,t,timer,last,done⟩ := endLoss e env links entry tidied
  exact ⟨bytes v.mem,de,te,t,⟨detect,effect,detected.shape,bound,timer⟩,
    (first.append path).append last,done⟩

end Quic.OnLossTimer.X86_64
