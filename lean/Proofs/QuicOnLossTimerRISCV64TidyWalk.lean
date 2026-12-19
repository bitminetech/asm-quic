import Proofs.QuicOnLossTimerRISCV64TidyBack
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {m : Bytes}
variable {c : Children RAMMachine} {pack : TidyLog → c.Log}

structure SupportsTidy (a : Invocation) (c : Children RAMMachine) (pack : TidyLog → c.Log) : Prop where
  raw : ∀ s t, c.run .tidy s t ↔ tidyRaw a s t
  witnessed : ∀ {s t : RAMMachine} {es : TidyLog} {r : Ring} {n : Nat} {m : Bytes},
    TidyStart a r n m s → RingTidy.RISCV64.FullEntry (tidyCall a s) →
    tidyReturn a (a.b.resume .linuxRV 2) es s t → es.length ≤ 13*n + 15 → c.witness .tidy s t (pack es)

def tidyLog (pack : TidyLog → c.Log) (p : Buffers) (es : TidyLog) :=
  (tidySendLog p).map Observation.step ++ [.nested .tidy (pack es)]

theorem callTidy (e : Loaded load a) (z : TidyEnv a) (links : SupportsTidy a c pack)
    (h : Detected a s r n) :
    let es := tidyTrace a.b r n (bytes a s) .linuxRV
    ∃ t, Walk a c (tidyLog (c := c) pack a.b es) s t ∧
      es.length ≤ 13*n + 15 ∧ Updated a t 110 (trimmedState a.b r n (bytes a s)) := by
  intro es
  obtain ⟨u,run,start,held⟩ := tidySend e h
  obtain ⟨t,path,bound,back⟩ := start.executeTidy e z held
  have pc : engine.pc u = some (a.b.child .tidy) := start.pc
  have child : Walk a c [.nested .tidy (pack es)] u t := by
    refine .call .tidy pc ((links.raw _ _).mpr path.1)
      (links.witnessed start (start.admitEntry e z) path bound) ?_
    intro v other
    exact tidyUnique path.1 ((links.raw _ _).mp other)
  exact ⟨t,(tracked run (tidySendScope e)).append child,bound,back⟩

end Quic.OnLossTimer.RISCV64
