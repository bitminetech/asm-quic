import Proofs.QuicOnLossTimerARM64TidyBack
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {m : Bytes}
variable {c : Children State} {pack : TidyLog → c.Log}

structure SupportsTidy (a : Invocation os) (c : Children State) (pack : TidyLog → c.Log) : Prop where
  raw : ∀ s t, c.run .tidy s t ↔ tidyRaw (a.b.child .tidy) (a.b.resume os.profile 2) s t
  witnessed : ∀ {s t : State} {es : TidyLog} {r : Ring} {n : Nat} {m : Bytes},
    TidyStart a r n m s → RingTidy.ARM64.ExecutionEntry (a.b.child .tidy) s →
    tidyReturn (a.b.child .tidy) (a.b.resume os.profile 2) es s t → es.length ≤ 13*n + 15 → c.witness .tidy s t (pack es)

def tidyLog (pack : TidyLog → c.Log) (p : Buffers) (es : TidyLog) :=
  (tidySendLog p).map Observation.step ++ [.nested .tidy (pack es)]

theorem callTidy (e : Loaded load a) (z : TidyEnv a) (links : SupportsTidy a c pack)
    (h : Detected a s r n) :
    let es := tidyTrace a.b r n (bytes s.mem) os.profile
    ∃ t, Walk a c (tidyLog (c := c) pack a.b es) s t ∧
      es.length ≤ 13*n + 15 ∧ AfterTidy a t 144 (trimmedState a.b r n (bytes s.mem)) := by
  intro es
  obtain ⟨u,run,start,held⟩ := tidySend e h
  obtain ⟨t,path,bound,back⟩ := start.executeTidy e z held
  have pc : engine.pc u = some (a.b.child .tidy) := congrArg some start.pc
  have child : Walk a c [.nested .tidy (pack es)] u t := by
    refine .call .tidy pc ((links.raw _ _).mpr ⟨es,path⟩)
      (links.witnessed start (start.admitEntry e z) path bound) ?_
    intro v other
    obtain ⟨_,right⟩ := (links.raw _ _).mp other
    exact tidyUnique path right
  exact ⟨t,(tracked run (tidySendScope e)).append child,bound,back⟩

end Quic.OnLossTimer.ARM64
