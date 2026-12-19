import Proofs.QuicTPWriteEmission
import Proofs.QuicTPWriteRISCV64Enter

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

theorem Loaded.resumeAddress (e : Loaded l a) (k : Fin 6) :
    continuation (a.calls k) = a.b.entry + BitVec.ofNat 64 (resumeOffset k) := by
  have offsets : ∀ j : Fin 6, callOffset .linuxRV j + (Quic.Put24.Contract.Profile.linuxRV).callLength = resumeOffset j := by
    decide +kernel
  rw [continuation,e.bound.call,BitVec.add_assoc,← BitVec.ofNat_add,offsets]

theorem emitScope (e : Loaded l a) (k : Fin 6) (h : Reload .linuxRV a.b (bytes a s) key v off)
    (fit : off + (TPInt.encode key v).length ≤ 88) :
    Scoped .linuxRV a.b (emitLog a.b k off (TPInt.encode key v).length) := by
  unfold emitLog
  refine Scoped.append ?_ (copyScope e _ h.wire fit)
  unfold enterLog
  have g := e.geometry
  have bound : resumeOffset k ≤ 310 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code .linuxRV).size = 464 := by rfl
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (by rw [span];have := (fw (resumeOffset k + 0)).2;omega) (fw (resumeOffset k + 0)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (resumeOffset k + 4)).2;omega) (fw (resumeOffset k + 4)).1 (singleAccess h.cursor.scope)) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (resumeOffset k + 6)).2;omega) (fw (resumeOffset k + 6)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (resumeOffset k + 8)).2;omega) (fw (resumeOffset k + 8)).1 (singleAccess h.count.scope)) ?_
  exact Scoped.empty

def emittedTrace (b : Buffers) (k : Fin 6) (off n : Nat) (log : CallLog) :
    List (Observation CallLog) :=
  .nested .integer log :: (emitLog b k off n).map Observation.step

theorem emittedCost (b : Buffers) (k : Fin 6) (off n : Nat) (log : CallLog) :
    cost charge (emittedTrace b k off n log) = charge log + (5 + 6 * n) := by
  rw [emittedTrace,costInvoke,emitLog,List.length_append,copyLength]
  have len : (enterLog b k).length = 4 := rfl
  omega

theorem Prepared.emit (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a)
    (saved : wordAt (bytes a s) (field .linuxRV a.b 24) = dest a.b off)
    (fit : off + (TPInt.encode key v).length ≤ 88) :
    ∃ t u log, Route engine .linuxRV a.b (children a)
        (emittedTrace a.b k off (TPInt.encode key v).length log) s u ∧
      Reports a k key v log ∧ Back a k key v s t ∧
      Copied l a (integerIndex k) (field .linuxRV a.b 40) (TPInt.encode key v) off t u ∧
      packet a.b (bytes a s) (bytes a u) off (TPInt.encode key v) := by
  obtain ⟨t,log,route,report,back⟩ := h.invoke e z
  have reload := back.result.reload e.geometry saved
  have pc : At (a := a) l t (resumeOffset k + 0) := by
    refine ⟨?_,back.framed⟩
    rw [back.pc,e.resumeAddress,← e.located.entry]
    rfl
  have sp : HasWord t 2 (a.b.fp .linuxRV) := by
    have w := back.sp
    simp only [Buffers.childSP,Quic.Put24.Contract.Profile.stack,BitVec.ofNat_eq_ofNat,BitVec.sub_zero] at w
    exact w
  obtain ⟨u,path,d⟩ := enter e reload pc sp back.zero fit
  exact ⟨t,u,log,route.append (.block path.path (emitScope e k reload fit)),report,back,d,
    back.result.emitted e.geometry d.data.done⟩

end Quic.TPWrite.RISCV64
