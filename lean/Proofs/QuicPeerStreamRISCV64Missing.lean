import Proofs.QuicPeerStreamRISCV64Loop
import Proofs.QuicPeerStreamDecisions

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def localEvents (a : Invocation) : List Observation :=
  if ordinal a.input < param a.input 2152 then (localCheckLog a.b a.input).map Observation.step
  else (localCheckLog a.b a.input).map Observation.step ++ (badStateLog a.b).map Observation.step

def openEvents (a : Invocation) : List Observation :=
  if ordinal a.input < param a.input 2160 then (openCheckLog a.b a.input).map Observation.step
  else ((openCheckLog a.b a.input).map Observation.step ++ (maskLog a.b).map Observation.step) ++
    loopEvents a (attempts a.input)

def peerEvents (a : Invocation) : List Observation :=
  (limitCheckLog a.b a.input).map Observation.step ++
    if param a.input 2168 ≤ ordinal a.input then (badStreamLog a.b).map Observation.step
    else openEvents a

def missingEvents (a : Invocation) : List Observation :=
  (roleLog a.b a.input).map Observation.step ++
    if initiator a.input = param a.input 16 then localEvents a else peerEvents a

theorem local_run (e : Loaded load a) (c : Shifted a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 100))
    (status : HasWord s 10 (0)) (null : HasWord s 13 (0))
    (id : HasWord s 18 (BitVec.ofNat 64 a.input.id.val)) (ord : HasWord s 19 (BitVec.ofNat 64 (ordinal a.input))) :
    ∃ t, Route engine .linuxRV a.b (children a) (localEvents a) s t ∧
      cost (localEvents a) ≤ 12 ∧ Arrives a t (localResult a.input) := by
  obtain ⟨u,path,h,_,atU,z,n,_⟩ := localCheck e c pc status null id ord
  unfold localEvents localResult
  by_cases earlier : ordinal a.input < param a.input 2152
  · rw [if_pos ((ordinalLT _ _).mpr earlier)] at atU
    rw [if_pos earlier, if_pos earlier]
    refine ⟨u,.block path (localCheckLogScope e),?_,original a,
      ⟨h.epilogue,h.output,atU,z,n⟩,Agree.refl _ _⟩
    simp only [cost_append,cost_steps,localCheckLog,List.length_cons,List.length_nil]
    decide
  · rw [if_neg (mt (ordinalLT _ _).mp earlier)] at atU
    rw [if_neg earlier, if_neg earlier]
    obtain ⟨t,stop,done⟩ := badState e h.epilogue h.output atU n
    refine ⟨t,.append (.block path (localCheckLogScope e)) (.block stop (badStateLogScope e)),
      ?_,original a,done,Agree.refl _ _⟩
    simp only [cost_append,cost_steps,localCheckLog,badStateLog,List.length_cons,List.length_nil]
    decide

theorem open_run (e : Loaded load a) (grant : CreateLease a) (c : Shifted a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 120))
    (status : HasWord s 10 (0)) (null : HasWord s 13 (0))
    (id : HasWord s 18 (BitVec.ofNat 64 a.input.id.val)) (ord : HasWord s 19 (BitVec.ofNat 64 (ordinal a.input))) :
    ∃ t, Route engine .linuxRV a.b (children a) (openEvents a) s t ∧
      cost (openEvents a) ≤ loopBudget a.input.layout 0 + 12 ∧ Arrives a t (peerRun a.input) := by
  obtain ⟨u,path,h,_,atU,z,n,id',ord',cur⟩ := openCheck e c pc status null id ord
  unfold openEvents peerRun
  by_cases earlier : ordinal a.input < param a.input 2160
  · rw [if_pos ((ordinalLT _ _).mpr earlier)] at atU
    rw [if_pos earlier, if_pos earlier]
    refine ⟨u,.block path (openCheckLogScope e),?_,original a,
      ⟨h.epilogue,h.output,atU,z,n⟩,Agree.refl _ _⟩
    simp only [cost_append,cost_steps,openCheckLog,List.length_cons,List.length_nil]
    omega
  · rw [if_neg (mt (ordinalLT _ _).mp earlier)] at atU
    rw [if_neg earlier, if_neg earlier]
    obtain ⟨v,r,ready⟩ := mask e h atU id' ord' cur
    obtain ⟨t,p,bound,done⟩ := loop_run e grant (ordinal a.input - param a.input 2160)
      ready (Agree.refl _ _) a.input.input.directory (by omega)
    refine ⟨t,.append (.append (.block path (openCheckLogScope e)) (.block r (maskLogScope e))) p,
      ?_,done⟩
    have small : cost (loopEvents a (attempts a.input)) ≤ loopBudget a.input.layout 0 :=
      Nat.le_trans bound (budget_empty _ _)
    simp only [cost_append,cost_steps,openCheckLog,maskLog,List.length_cons,List.length_nil]
    omega

theorem peer_run (e : Loaded load a) (grant : CreateLease a) (c : Shifted a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 114))
    (status : HasWord s 10 (0)) (null : HasWord s 13 (0))
    (id : HasWord s 18 (BitVec.ofNat 64 a.input.id.val)) (ord : HasWord s 19 (BitVec.ofNat 64 (ordinal a.input))) :
    ∃ t, Route engine .linuxRV a.b (children a) (peerEvents a) s t ∧
      cost (peerEvents a) ≤ loopBudget a.input.layout 0 + 24 ∧ Arrives a t (peerResult a.input) := by
  obtain ⟨u,path,h,_,atU,z,n,id',ord'⟩ := limitCheck e c pc status null id ord
  unfold peerEvents peerResult
  by_cases over : param a.input 2168 ≤ ordinal a.input
  · rw [if_pos ((fullLimit _).mpr over)] at atU
    rw [if_pos over, if_pos over]
    obtain ⟨t,p,done⟩ := badStream e h.epilogue h.output atU n
    refine ⟨t,.append (.block path (limitCheckLogScope e)) (.block p (badStreamLogScope e)),?_,
      original a,done,Agree.refl _ _⟩
    simp only [cost_append,cost_steps,limitCheckLog,badStreamLog,List.length_cons,List.length_nil]
    omega
  · rw [if_neg (mt (fullLimit _).mp over)] at atU
    rw [if_neg over, if_neg over]
    obtain ⟨t,p,bound,done⟩ := open_run e grant h atU z n id' ord'
    refine ⟨t,.append (.block path (limitCheckLogScope e)) p,?_,done⟩
    simp only [cost_append,cost_steps,limitCheckLog,List.length_cons,List.length_nil]
    omega

theorem missing_run (e : Loaded load a) (grant : CreateLease a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 80)) (status : HasWord s 10 (0))
    (id : HasWord s 18 (BitVec.ofNat 64 a.input.id.val)) :
    ∃ t, Route engine .linuxRV a.b (children a) (missingEvents a) s t ∧
      cost (missingEvents a) ≤ loopBudget a.input.layout 0 + 36 ∧
      Arrives a t (missing a.input.layout (before a.input) a.input.id.val) := by
  obtain ⟨u,path,h,_,atU,z,n,id',ord⟩ := role e c pc status id
  unfold missingEvents
  rw [missingResult]
  by_cases same : initiator a.input = param a.input 16
  · rw [if_neg (mt (roleNE _).mp (fun h => h same))] at atU
    rw [if_pos same, if_pos same]
    obtain ⟨t,p,bound,done⟩ := local_run e h atU z n id' ord
    refine ⟨t,.append (.block path (roleLogScope e)) p,?_,done⟩
    simp only [cost_append,cost_steps,roleLog,List.length_cons,List.length_nil]
    omega
  · rw [if_pos ((roleNE _).mpr same)] at atU
    rw [if_neg same, if_neg same]
    obtain ⟨t,p,bound,done⟩ := peer_run e grant h atU z n id' ord
    refine ⟨t,.append (.block path (roleLogScope e)) p,?_,done⟩
    simp only [cost_append,cost_steps,roleLog,List.length_cons,List.length_nil]
    omega

end Quic.PeerStream.RISCV64
