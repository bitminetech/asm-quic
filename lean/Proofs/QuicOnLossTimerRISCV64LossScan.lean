import Proofs.QuicOnLossTimerRISCV64LossBump
import Proofs.QuicOnLossTimerRISCV64LossLookup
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

abbrev SpaceLog := List Space.Registered.TraceEvent
variable {c : Children RAMMachine} {pack : SpaceLog → c.Log}

structure SupportsSpace (a : Invocation) (c : Children RAMMachine) (pack : SpaceLog → c.Log) : Prop where
  raw : ∀ s t, c.run .space s t ↔ spaceRaw s t
  witnessed : ∀ (k : Lookup) s t log, SpaceRun a (a.calls k.index) s log t →
    log.length ≤ 7 → Space.Registered.Footprint .linuxRV (pnKey a.b k) →
    c.witness .space s t (pack log)

def lookupLog (pack : SpaceLog → c.Log) (a : Invocation) (k : Lookup)
    (before after : List Event) : List (Observation c.Log) :=
  (before.map Observation.step ++ [.nested .space (pack (pnTrace a k))]) ++ after.map Observation.step

abbrev Walk (a : Invocation) (c : Children RAMMachine) := Route engine .linuxRV a.b c

theorem tracked {es} (h : Runs a es s t) (scope : Scoped .linuxRV a.b es) :
    Walk a c (es.map Observation.step) s t := .block h.path scope

theorem ViaLookup.walk {k before after} (h : ViaLookup a k before after s t)
    (e : Loaded load a) (links : SupportsSpace a c pack) :
    Walk a c (lookupLog (c := c) pack a k before after) s t := by
  obtain ⟨pre,post,u,v,lhs,pc,go,len,foot,rhs⟩ := h
  have raw := go.raw
  refine .append (.append (tracked lhs pre)
    (.call .space pc ((links.raw _ _).mpr raw) (links.witnessed k _ _ _ go len foot) ?_)) (tracked rhs post)
  exact fun _ other => spaceRaw_unique raw ((links.raw _ _).mp other)

def turnLog (pack : SpaceLog → c.Log) (a : Invocation) (q : Space) (best : Option Space) :=
  (lookupLog (c := c) pack a .loss (lossSendLog a.b) (lossRecvLog a.b) ++
    (compareLog a.b (times a) best q).map Observation.step) ++
    (lossBumpLog a.b).map Observation.step

theorem turn (e : Loaded load a) (env : SpaceEnv a) (links : SupportsSpace a c pack)
    (r : Scan a s 34 q.id best) :
    ∃ t, Walk a c (turnLog (c := c) pack a q best) s t ∧
      Scan a t (if (q.id+1).toNat < (3 : Address).toNat then 34 else 70)
        (q.id+1) (consider (times a) best q) ∧ AcrossScan s t := by
  obtain ⟨u,via,found,ok⟩ := lossLookup e env r.ready r.lead.index (valid_id q)
  obtain ⟨v,cmp,scope,scan⟩ := compareLoss (q := q) e found (r.lead.cross found.keeps)
  obtain ⟨w,inc,next⟩ := lossBump e scan
  exact ⟨w,((via.walk e links).append (tracked cmp scope)).append (tracked inc (lossBumpScope e)),next,ok.chain ((scan_keeps cmp).chain (scan_keeps inc))⟩

def lossScanLog (pack : SpaceLog → c.Log) (a : Invocation) :=
  let t := times a
  let first := consider t none .initial
  let second := consider t first .handshake
  ((turnLog (c := c) pack a .initial none ++ turnLog (c := c) pack a .handshake first) ++
    turnLog (c := c) pack a .application second)

theorem lossScan (e : Loaded load a) (env : SpaceEnv a) (links : SupportsSpace a c pack)
    (r : Started a s) :
    ∃ t, Walk a c (lossScanLog (c := c) pack a) s t ∧
      Scan a t 70 3 (earliest (times a)) ∧ AcrossScan s t := by
  obtain ⟨u,ri,si,ki⟩ := turn (q := .initial) e env links r.scan
  obtain ⟨v,rh,sh,kh⟩ := turn (q := .handshake) e env links si
  obtain ⟨w,ra,sa,ka⟩ := turn (q := .application) e env links sh
  rw [← scanned]
  exact ⟨w,(ri.append rh).append ra,sa,ki.chain (kh.chain ka)⟩

end Quic.OnLossTimer.RISCV64
