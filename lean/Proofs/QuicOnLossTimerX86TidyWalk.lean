import Proofs.QuicOnLossTimerX86TidyBack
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
variable {r : Ring} {n : Nat} {m : Bytes}
variable {c : Children Cpu} {pack : TidyLog → c.Log}

structure SupportsTidy (a : Invocation os) (c : Children Cpu) (pack : TidyLog → c.Log) : Prop where
  raw : ∀ s t, c.run .tidy s t ↔ tidyRaw (a.b.child .tidy) (a.b.resume os.profile 2) s t
  witnessed : ∀ {s t : Cpu} {es : TidyLog} {r : Ring} {n : Nat} {m : Bytes},
    TidyStart a r n m s → RingTidy.X86_64.ExecutionEntry (a.b.child .tidy) s →
    tidyReturn (a.b.child .tidy) (a.b.resume os.profile 2) es s t → es.length ≤ 13*n + 15 → c.witness .tidy s t (pack es)

def tidyLog (pack : TidyLog → c.Log) (p : Buffers) (es : TidyLog) :=
  (tidySendLog p).map Observation.step ++ [.nested .tidy (pack es)]

theorem callTidy (e : Loaded load a) (z : TidyEnv a) (links : SupportsTidy a c pack)
    (h : Detected a s r n) :
    let es := tidyTrace a.b r n (bytes s.mem) os.profile
    ∃ t, Walk a c (tidyLog (c := c) pack a.b es) s t ∧
      es.length ≤ 13*n + 15 ∧ Updated a t 139 (trimmedState a.b r n (bytes s.mem)) := by
  intro es

  have canon : canonical (a.b.child .tidy) = true := by
    have hit := region_hit z.valid (i := 0) (by change 0 < 66;decide)
    change (tidyCode a.b).Contains (a.b.child .tidy + 0#64) at hit
    rw [BitVec.add_zero] at hit
    exact (z.executable _ hit).2
  obtain ⟨u,run,start,held⟩ := tidySend e canon h
  obtain ⟨t,path,bound,back⟩ := start.executeTidy e z held
  have pc : engine.pc u = some (a.b.child .tidy) := congrArg some start.pc
  have child : Walk a c [.nested .tidy (pack es)] u t := by
    refine .call .tidy pc ((links.raw _ _).mpr ⟨es,path⟩)
      (links.witnessed start (start.admitEntry e z) path bound) ?_
    intro v other
    obtain ⟨_,right⟩ := (links.raw _ _).mp other
    exact tidyUnique path right
  exact ⟨t,(tracked run (tidySendScope e)).append child,bound,back⟩

end Quic.OnLossTimer.X86_64
