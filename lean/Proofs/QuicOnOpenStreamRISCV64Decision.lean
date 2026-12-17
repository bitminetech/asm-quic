import Proofs.QuicOnOpenStreamRISCV64Status

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.Slot.Registered (Obs)

def creationLog (b : Buffers) (x : Input) :=
  ((stageLog b ++ createLog b).map Observation.step ++
    [.create (createTrace b x)]) ++ (newTest b).map Observation.step

def initialLog (b : Buffers) (x : Input) (es : List Obs) :=
  (lookupLog b es ++ (gateLog b x).map Observation.step) ++
    (if x.Active then creationLog b x else [])

theorem initial_public {a' : Invocation} {es fs} (h : LookupLog a es) (k : LookupLog a' fs)
    (eq : a.b = a'.b) (pub : Public a.x a'.x) :
    initialLog a.b a.x es = initialLog a'.b a'.x fs := by
  unfold initialLog
  rw [eq,lookup_trace h k eq pub,gate_public pub]
  by_cases active : a.x.Active
  · rw [if_pos active,if_pos (pub.active.mp active)]
    unfold creationLog createTrace
    rw [creationKey_same pub active]
  · rw [if_neg active,if_neg (mt pub.active.mpr active)]

def Decision (a : Invocation) (t : RAMMachine) :=
  (a.x.opened = none ∧ Control a (original a) t ∧ t.regs.get? .PC = some (address (buffers a).entry 92)) ∨
  (t.regs.get? .PC = some (address (buffers a).entry 78) ∧ Control a (bytes a t) t ∧
    wordAt (bytes a t) (a.b.request .linuxRV) = a.x.offset ∧ ∃ i, Installed a.b a.x (bytes a t) i)

theorem prepare (e : Loaded load a) :
    ∃ t es, LookupLog a es ∧ Route engine .linuxRV a.b (children a)
      (initialLog a.b a.x es) a.initial t ∧
      (a.x.Active → (createTrace a.b a.x).length ≤ StreamNew.Registered.fuel a.x.layout) ∧
      Decision a t := by
  obtain ⟨u,es,lookup,log,held,pc,word⟩ := execute_lookup e
  obtain ⟨v,path,scope,c,next,offset,nine⟩ := gate e held pc word
  have entry := lookup.append (.block path scope)
  unfold initialLog
  unfold gatePC at next
  by_cases active : a.x.Active
  · rw [if_pos active] at next ⊢
    obtain ⟨s,stage,ready⟩ := creation_launch e c next offset (nine active)
    obtain ⟨z,w⟩ := child_run e ready active
    obtain ⟨run,bound⟩ := child_route e ready active w
    have through := (Route.block (c := children a) stage
      ((stage_scope e).append (create_scope e))).append run
    obtain ⟨pcz,failure|success⟩ := child_outcome e ready active w
    · obtain ⟨no,keep,status⟩ := failure
      obtain ⟨t,test,ctl,_,dest,_⟩ := newTest_1 e keep pcz status
      exact ⟨t,es,log,entry.append (through.append (.block test (newTest_scope e))),
        fun _ => bound,.inl ⟨no,ctl,dest⟩⟩
    · obtain ⟨status,keep,off,found⟩ := success
      obtain ⟨t,test,ctl,same,dest,_⟩ := newTest_0 e keep pcz status
      refine ⟨t,es,log,entry.append (through.append (.block test (newTest_scope e))),
        fun _ => bound,.inr ⟨dest,?_⟩⟩
      rw [bytes_mem_congr (a := a) (s := t) (t := z) same]
      exact ⟨ctl,off,found⟩
  · rw [if_neg active] at next ⊢
    refine ⟨v,es,log,?_,fun h => (active h).elim,
      .inl ⟨by simp [Input.opened,active],c,next⟩⟩
    rw [List.append_nil];exact entry

end Quic.OnOpenStream.RISCV64
