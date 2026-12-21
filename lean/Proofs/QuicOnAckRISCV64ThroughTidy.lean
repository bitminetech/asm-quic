import Proofs.QuicOnAckRISCV64TidyExecute
import Expected.QuicOnAckRISCV64TidyEnv

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {origin : RAMMachine}
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {slots : List (Nat × Address)} {t : RAMMachine}

variable {q : Request} {k : SpaceID} {w : Bytes} {z : Evidence}

def tidyChildren (a : Invocation) (rest : Children RAMMachine) : Children RAMMachine where
  Log := Sum TidyLog rest.Log
  run j s t := match j with
    | .tidy => tidyRaw a s t
    | _ => rest.run j s t
  witness j s t log := match j,log with
    | .tidy,.inl es => tidyReturn a (resume a.b .tidy) es s t
    | .tidy,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness j s t es

abbrev CleanupTrace (α : Type) := GrowthTrace (Sum TidyLog α)

def cleanupCharge {α : Type} (charge : α → Nat) :=
  growthCharge (Sum.elim (fun es : TidyLog => es.length) charge)

def cleanupLog (α : Type) (a : Invocation) (es : TidyLog) : CleanupTrace α :=
  (prepareTidyLog a.b).map Observation.step ++
    [Observation.step (callEvent a.b .tidy),.nested .tidy (.inr (.inr (.inr (.inr (.inr (.inr (.inl es)))))))]

theorem cleanupCost {α : Type} (charge : α → Nat) (a : Invocation) (es : TidyLog) :
    cost (cleanupCharge charge) (cleanupLog α a es) ≤ 5 + es.length := by
  rw [cleanupLog,costAppend,costSteps]
  change 4 + (1 + (es.length + 0)) ≤ _
  omega

theorem throughTidy (e : Loaded l a) (code : TidyEnv a) (y : GoneEnv a) (env : DetectEnv a)
    (rest : Children RAMMachine) (view : RingView a.b w r n) (headValid : r.head < r.capacity)
    (h : Sweep (origin := origin) l a q k m w z s 638) :
    let es := tidyTrace a.b r n w .linuxRV
    ∃ t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a (tidyChildren a rest)))))))
      (cleanupLog rest.Log a es) s t ∧
      Sweep (origin := t) l a q k m (trimmedState a.b r n w) z t 656 ∧
      es.length ≤ 13*n + 15 := by
  intro es
  obtain ⟨s₁,prep,next,args⟩ := prepareTidy e h view
  let start := callStep l.actualEntry (callOffset .tidy) (a.b.child Call.tidy.kind) s₁
  obtain ⟨edge,child⟩ := enterTidy e code next.active next.bank args view headValid
  obtain ⟨t,checked,bound,done⟩ := executeTidy e code next child
  have raw : tidyRaw a start t := checked.1
  have unique : ∀ u, tidyRaw a start u → t = u := by
    exact fun _ run => tidyUnique raw run
  have call : Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a (tidyChildren a rest)))))))
      [.nested .tidy (.inr (.inr (.inr (.inr (.inr (.inr (.inl es)))))))] start t :=
    .call .tidy (Call.tidy.present .linuxRV) child.pc raw checked unique
  exact ⟨t,.append (.block prep (prepareTidyScope e)) (.append (.block edge (callScope e .tidy)) call),
    done,bound⟩

end Quic.OnAck.RISCV64
