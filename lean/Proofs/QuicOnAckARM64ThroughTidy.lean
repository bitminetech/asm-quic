import Proofs.QuicOnAckARM64TidyExecute
import Expected.QuicOnAckARM64TidyEnv

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.TPWrite.ARM64 (read_word)
open Arm64
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {slots : List (Nat × Address)} {t : Arm64.State}

variable {q : Request} {k : SpaceID} {w : Bytes} {z : Evidence}

def tidyChildren (a : Invocation os) (rest : Children Arm64.State) : Children Arm64.State where
  Log := Sum TidyLog rest.Log
  run j s t := match j with
    | .tidy => tidyRaw (a.b.child .tidy) (resume a.b .tidy) s t
    | _ => rest.run j s t
  witness j s t log := match j,log with
    | .tidy,.inl es => tidyReturn (a.b.child .tidy) (resume a.b .tidy) es s t
    | .tidy,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness j s t es

abbrev CleanupTrace (α : Type) := GrowthTrace (Sum TidyLog α)

def cleanupCharge {α : Type} (charge : α → Nat) :=
  growthCharge (Sum.elim (fun es : TidyLog => es.length) charge)

def cleanupLog (α : Type) (a : Invocation os) (es : TidyLog) : CleanupTrace α :=
  (prepareTidyLog a.b).map Observation.step ++
    [Observation.step (callEvent a.b .tidy),.nested .tidy (.inr (.inr (.inr (.inr (.inr (.inr (.inl es)))))))]

theorem cleanupCost {α : Type} (charge : α → Nat) (a : Invocation os) (es : TidyLog) :
    cost (cleanupCharge charge) (cleanupLog α a es) ≤ 5 + es.length := by
  rw [cleanupLog,costAppend,costSteps]
  change 3 + (1 + (es.length + 0)) ≤ _
  omega

theorem throughTidy (e : Loaded l a) (code : TidyEnv a) (y : GoneEnv a) (env : DetectEnv a)
    (rest : Children Arm64.State) (view : RingView a.b w r n) (headValid : r.head < r.capacity)
    (h : Sweep a q k m w z s 748) :
    let es := tidyTrace a.b r n w os.profile
    ∃ t, Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a (tidyChildren a rest)))))))
      (cleanupLog rest.Log a es) s t ∧
      Sweep a q k m (trimmedState a.b r n w) z t 764 ∧
      es.length ≤ 13*n + 15 := by
  intro es
  obtain ⟨s₁,prep,next,args⟩ := prepareTidy e h view
  let start := invoke a.b .tidy s₁
  obtain ⟨edge,child⟩ := enterTidy e next.active next.bank args view headValid
  obtain ⟨t,checked,bound,done⟩ := executeTidy e code next child
  have raw : tidyRaw (a.b.child .tidy) (resume a.b .tidy) start t := ⟨es,checked⟩
  have unique : ∀ u, tidyRaw (a.b.child .tidy) (resume a.b .tidy) start u → t = u := by
    rintro u ⟨_,run⟩
    exact tidyUnique checked run
  have call : Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a (tidyChildren a rest)))))))
      [.nested .tidy (.inr (.inr (.inr (.inr (.inr (.inr (.inl es)))))))] start t :=
    .call .tidy (Call.tidy.present os.profile) (congrArg some child.pc) raw checked unique
  exact ⟨t,.append (.block prep (prepareTidyScope e)) (.append (.block edge (callScope e .tidy)) call),
    done,bound⟩

end Quic.OnAck.ARM64
