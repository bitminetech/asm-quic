import Proofs.QuicOnLossTimerARM64LossBump
import Proofs.QuicOnLossTimerARM64LossLookup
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

abbrev SpaceLog := List Space.Registered.TraceEvent
variable {c : Children State} {pack : SpaceLog → c.Log}

structure SupportsSpace (a : Invocation os) (c : Children State) (pack : SpaceLog → c.Log) : Prop where
  raw : ∀ s t, c.run .space s t ↔ spaceRaw (a.b.child .space) s t
  witnessed : ∀ (k : Lookup) s t log, SpaceRun (a.calls k.index) s log t →
    log.length ≤ 7 → Space.Registered.Footprint os.profile (pnKey a.b k os.profile) →
    c.witness .space s t (pack log)

def lookupLog (pack : SpaceLog → c.Log) (a : Invocation os) (k : Lookup)
    (before after : List Event) : List (Observation c.Log) :=
  (before.map Observation.step ++ [.nested .space (pack (pnTrace a k))]) ++ after.map Observation.step

abbrev Walk (a : Invocation os) (c : Children State) := Route engine os.profile a.b c

theorem tracked {es} (h : Runs a es s t) (scope : Scoped os.profile a.b es) :
    Walk a c (es.map Observation.step) s t := .block h scope

theorem ViaLookup.walk {k before after} (h : ViaLookup a k before after s t)
    (e : Loaded load a) (links : SupportsSpace a c pack) :
    Walk a c (lookupLog (c := c) pack a k before after) s t := by
  obtain ⟨pre,post,u,v,lhs,pc,go,len,foot,rhs⟩ := h
  have raw := go.raw
  rw [e.bound.lookup k] at raw
  refine .append (.append (tracked lhs pre)
    (.call .space pc ((links.raw _ _).mpr raw) (links.witnessed k _ _ _ go len foot) ?_)) (tracked rhs post)
  exact fun _ other => spaceRaw_unique raw ((links.raw _ _).mp other)

def turnLog (pack : SpaceLog → c.Log) (a : Invocation os) (q : Space) (best : Option Space) :=
  (lookupLog (c := c) pack a .loss (lossSendLog a.b) (lossRecvLog a.b) ++
    (compareLog a.b (times a) best q).map Observation.step) ++
    (lossBumpLog a.b).map Observation.step

theorem turn (e : Loaded load a) (env : SpaceEnv a) (links : SupportsSpace a c pack)
    (r : Scan a s 40 q.id best) :
    ∃ t, Walk a c (turnLog (c := c) pack a q best) s t ∧
      Scan a t (if (q.id+1).toNat < (3 : Address).toNat then 40 else 100)
        (q.id+1) (consider (times a) best q) := by
  obtain ⟨u,via,found⟩ := lossLookup e env r.ready r.lead.index (valid_id q)
  obtain ⟨v,cmp,scope,scan⟩ := compareLoss (q := q) e found (r.lead.cross found.keeps)
  obtain ⟨w,inc,next⟩ := lossBump e scan
  exact ⟨w,((via.walk e links).append (tracked cmp scope)).append (tracked inc (lossBumpScope e)),next⟩

def lossScanLog (pack : SpaceLog → c.Log) (a : Invocation os) :=
  let t := times a
  let first := consider t none .initial
  let second := consider t first .handshake
  ((turnLog (c := c) pack a .initial none ++ turnLog (c := c) pack a .handshake first) ++
    turnLog (c := c) pack a .application second)

theorem lossScan (e : Loaded load a) (env : SpaceEnv a) (links : SupportsSpace a c pack)
    (r : Started a s) :
    ∃ t, Walk a c (lossScanLog (c := c) pack a) s t ∧
      Scan a t 100 3 (earliest (times a)) := by
  obtain ⟨u,ri,si⟩ := turn (q := .initial) e env links r.scan
  obtain ⟨v,rh,sh⟩ := turn (q := .handshake) e env links si
  obtain ⟨w,ra,sa⟩ := turn (q := .application) e env links sh
  rw [← scanned]
  exact ⟨w,(ri.append rh).append ra,sa⟩

end Quic.OnLossTimer.ARM64
