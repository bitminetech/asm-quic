import Proofs.QuicOnLossTimerRISCV64KeyTest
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

def fallbackLog (p : Buffers) (v : Address) :=
  if v &&& 2#64 = 0#64 then hasHandshakeLog p
  else if v &&& 4#64 ≠ 0#64 then hasHandshakeLog p ++ keysDiscardedLog p
  else (hasHandshakeLog p ++ keysDiscardedLog p) ++ useHandshakeLog p

theorem fallback {v : Address} (e : Loaded load a) (h : KeyState a 254 v s) :
    ∃ t, Runs a (fallbackLog a.b v) s t ∧ Scoped .linuxRV a.b (fallbackLog a.b v) ∧
      Selection a 272 (antiDeadlock v).id t := by
  obtain ⟨u,first,check⟩ := hasHandshake e h
  rw [antiFlags,fallbackLog]
  by_cases missing : v &&& 2#64 = 0#64
  · rw [if_pos missing] at check
    rw [if_pos missing,if_pos missing]
    exact ⟨u,first,hasHandshakeScope e,check.sel⟩
  rw [if_neg missing] at check
  rw [if_neg missing,if_neg missing]
  obtain ⟨w,second,more⟩ := keysDiscarded e check
  have perm := (hasHandshakeScope e).append (keysDiscardedScope e)
  by_cases gone : v &&& 4#64 ≠ 0#64
  · rw [if_pos gone] at more
    rw [if_pos gone,if_pos gone]
    exact ⟨w,first.append second,perm,more.sel⟩
  rw [if_neg gone] at more
  rw [if_neg gone,if_neg gone]
  obtain ⟨t,choose,sel⟩ := useHandshake e more.sel.ready
  exact ⟨t,(first.append second).append choose,perm.append (useHandshakeScope e),sel⟩

variable {c : Children RAMMachine} {pack : SpaceLog → c.Log}

def keyPath (pack : SpaceLog → c.Log) (a : Invocation) :=
  (((startKeysLog a.b).map Observation.step ++
    lookupLog (c := c) pack a .keys (keysSendLog a.b) (keysRecvLog a.b)) ++
    (readKeysLog a.b).map Observation.step) ++
    (fallbackLog a.b (handshakeFlags a)).map Observation.step

theorem keyChoice (e : Loaded load a) (z : SpaceEnv a) (links : SupportsSpace a c pack)
    (r : Ready a s 232) :
    ∃ t, Walk a c (keyPath (c := c) pack a) s t ∧
      Selection a 272 (antiDeadlock (handshakeFlags a)).id t := by
  obtain ⟨u,first,setup⟩ := startKeys e r
  obtain ⟨v,via,found⟩ := keysLookup (x := Space.handshake.id) e z setup.ready rfl (valid_id _)
  have hand : Selection a 250 0 v :=
    ⟨found.ready,found.keeps.2.2.1.trans setup.value⟩
  obtain ⟨w,run,word⟩ := readKeys e hand found.base
  obtain ⟨t,last,scope,sel⟩ := fallback e word
  exact ⟨t,(((tracked first (startKeysScope e)).append (via.walk e links)).append
    (tracked run (readKeysScope e))).append (tracked last scope),sel⟩

def pickPath (pack : SpaceLog → c.Log) (a : Invocation) (best : Option Space) :=
  (checkBestLog a.b).map Observation.step ++
    match best with
    | none => keyPath (c := c) pack a
    | some _ => []

theorem pick (e : Loaded load a) (z : SpaceEnv a) (links : SupportsSpace a c pack)
    (r : Selection a 226 (spaceOrNone best) s) :
    ∃ t, Walk a c (pickPath (c := c) pack a best) s t ∧
      Selection a 272 (best.getD (antiDeadlock (handshakeFlags a))).id t := by
  obtain ⟨u,run,selected⟩ := checkBest e r.ready r.value
  have path : Walk a c _ s u := tracked run (checkBestScope e)
  cases best with
  | none =>
    rw [if_neg (show ¬ spaceOrNone none ≠ unset from fun h => h rfl)] at selected
    obtain ⟨t,last,sel⟩ := keyChoice e z links selected.ready
    exact ⟨t,path.append last,sel⟩
  | some q =>
    rw [if_pos (show spaceOrNone (some q) ≠ unset from neverSpace q)] at selected
    refine ⟨u,?_,selected⟩
    simp only [pickPath,List.append_nil]
    exact path

def selectedPath (pack : SpaceLog → c.Log) (a : Invocation) (best : Option Space) :=
  pickPath (c := c) pack a best ++
    lookupLog (c := c) pack a .selected (selectedSendLog a.b) (selectedRecvLog a.b)

theorem selectedSpace (e : Loaded load a) (z : SpaceEnv a) (links : SupportsSpace a c pack)
    {f : Space → Address} (r : ProbeScan a f s 226 3 best) :
    let q := best.getD (antiDeadlock (handshakeFlags a))
    ∃ t, Walk a c (selectedPath (c := c) pack a best) s t ∧ Ready a t 288 ∧
      HasWord t 10 (spaceBase a.b.connection q) ∧ HasWord t 20 (q.id) := by
  obtain ⟨u,path,sel⟩ := pick (best := best) e z links ⟨r.ready,r.lead.chosen⟩
  obtain ⟨v,via,found⟩ := selectedLookup e z sel.ready sel.value (valid_id _)
  exact ⟨v,path.append (via.walk e links),found.ready,found.base,found.keeps.2.2.1.trans sel.value⟩

end Quic.OnLossTimer.RISCV64
