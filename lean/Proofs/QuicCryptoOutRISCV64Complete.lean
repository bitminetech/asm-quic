import Proofs.QuicCryptoOutRISCV64FinishCopy
import Proofs.QuicCryptoOutRISCV64Front
import Proofs.QuicCryptoOutRISCV64Engine
import Expected.QuicCryptoOutRISCV64Machine
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def sentTrace (b : Buffers) (x : Input) (es : List TlsAppend.Access) :=
  ((formLog b ++ sendLog b).map Observation.step ++ [.transcript es]) ++
    (finishLog b x).map Observation.step

theorem sentBound (b : Buffers) (x : Input) {es : List TlsAppend.Access}
    (bound : es.length ≤ 16 + 6 * x.request.count) :
    cost (sentTrace b x es) ≤ 90 + 14 * x.request.count := by
  unfold sentTrace finishLog
  rw [cost_append,cost_append,cost_steps,cost_steps,cost_one]
  simp only [List.length_append,iterationsLength,Observation.cost]
  have fixed : (formLog b).length + (sendLog b).length + (startCopyLog b x.request.slot).length +
    (publishLog b x.request.slot).length + (sentLog b).length + (exitLog b).length ≤ 60 := by
    apply Nat.le_of_ble_eq_true;rfl
  omega

inductive Log (a : Invocation) : List Observation → Prop where
  | stopped (no : ¬ a.x.Proceed) : Log a (frontLog a.b a.x)
  | sent {u v : RAMMachine} {es : List TlsAppend.Access} (k : Transfer a u)
      (w : appendWitness a u v es) :
      Log a (frontLog a.b a.x ++ sentTrace a.b a.x es)

theorem Log.agree {b : Invocation} {other : Load .linuxRV} {es fs : List Observation}
    (e : Loaded load a) (e' : Loaded other b)
    (same : a.b = b.b) (pub : Public a.x b.x) (left : Log a es) (right : Log b fs) :
    es = fs := by
  cases left with
  | stopped no =>
    cases right with
    | stopped => rw [same,frontPublic b.b pub]
    | sent k _ => exact (no (pub.proceed.mpr k.args.good)).elim
  | sent k w =>
    cases right with
    | stopped no => exact (no (pub.proceed.mp k.args.good)).elim
    | sent k' w' =>
      have traces := Transfer.sameTrace e e' k k' w w' same pub
      unfold sentTrace
      rw [same,frontPublic b.b pub,traces,finishPublic b.b pub]

theorem completed (e : Loaded load a) {es : List Observation}
    (path : Route engine .linuxRV a.b (children a) es a.initial t)
    (f : Done (BitVec.ofNat 64 a.x.answer.status) a a.x.answer.state t)
    (len : cost es ≤ fuel a.x) : Completed machine a t es := by
  refine ⟨path,f.pc,⟨f.status,?_⟩,f.frame.2,f.abi,len⟩
  intro j hj
  exact f.view j (by rw [e.input.extent];exact hj)

theorem execute (e : Loaded load a) : ∃ t es, Completed machine a t es ∧ Log a es := by
  obtain ⟨s,r,limit,arrive⟩ := runFront e
  cases arrive with
  | finish no done =>
    exact ⟨s,_,completed e r done (by unfold fuel;omega),.stopped no⟩
  | send prepared known =>
    obtain ⟨u,r1,d⟩ := form e prepared
    obtain ⟨v,r2,k⟩ := send e d
    obtain ⟨es,w,proof⟩ := k.invoke e ((known.trans r1.known).trans r2.known)
    have before : Route engine .linuxRV a.b (children a)
        ((formLog a.b ++ sendLog a.b).map Observation.step) s v :=
      .block (r1.append r2).path ((formScope e).append (sendScope e))
    obtain ⟨t,last,done⟩ := finishCopy e ((k.post e proof).resume e k)
    have suffix : Route engine .linuxRV a.b (children a) (sentTrace a.b a.x es) s t :=
      (before.append (k.appendPath proof)).append last
    have bound := sentBound a.b a.x (k.traceBound e proof)
    exact ⟨t,_,completed e (r.append suffix) done
      (by rw [cost_append];unfold fuel;omega),.sent k proof⟩

theorem verified : Equal (requirements machine) := by
  apply Registered.implements (m := machine) deterministic
  · intro l a h
    exact ⟨h.geometry,h.input⟩
  · intro l a h
    obtain ⟨t,es,c,_⟩ := execute h
    exact ⟨t,es,c⟩
  · intro l a l' b e f same pub
    obtain ⟨t,es,c,x⟩ := execute e
    obtain ⟨u,fs,d,y⟩ := execute f
    have eq := Log.agree e f same pub x y
    subst fs
    exact ⟨t,u,es,c,d⟩

theorem linux_equal : LinuxExpected := verified

end Quic.CryptoOut.RISCV64
