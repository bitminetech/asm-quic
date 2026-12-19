import Proofs.QuicTPReadRISCV64CIDField
import Proofs.QuicTPReadRISCV64Numeric
import Proofs.QuicTPReadRebind
import Proofs.QuicTPReadIteration

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


variable {q q' : Pending} {y : Wire} {d : Invocation} {k : Load .linuxRV}

theorem identitySteps (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (g : CIDGrant a) (g' : CIDGrant d) (rest : Children RAMMachine)
    (layout : a.b = d.b) (ctx : PublicContext (peerContext a) (peerContext d)) :
  ∀ {s t cur wire y q q' key v w xs ys},
    LoopAt l a s 66 cur wire q → LoopAt k d t 66 cur y q' →
    erase q = erase q' → PublicWire (peerContext a) (peerContext d) wire y →
    field wire = some (key,v,xs) → field y = some (key,w,ys) →
    v.length = w.length → publicValue (peerContext a) key v = publicValue (peerContext d) key w →
    withoutToken q key →
    ∃ log : List (Observation (Sum (List Quic.Vget.TraceEvent) (Sum CIDTrace rest.Log))), ∃ u u',
      Route engine .linuxRV a.b (decodedChildren a (cidChildren a rest)) log s u ∧
      Route engine .linuxRV d.b (decodedChildren d (cidChildren d rest)) log t u' ∧
      AfterField l a u xs (accept (peerContext a) q key v) ∧
      AfterField k d u' ys (accept (peerContext d) q' key w) ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge (cidCharge charge)) log ≤ 240 * (v.length + 2) := by
  intro s t cur wire y q q' key v val xs ys left right start pub ok ok' sz value kind
  rcases handled kind with basic|⟨j,rfl,fresh⟩
  · obtain ⟨log,u,u',path,path',h,h',bound⟩ :=
      numericSteps e f z w (cidChildren a rest) layout ctx left right start pub ok ok' sz value basic
    have rebound : Route engine .linuxRV d.b (decodedChildren d (cidChildren d rest)) log t u' :=
      Route.rebindCID (rest := rest) (run := decoderReturn d) (witness := decoderWitness d)
        (old := cidReturn a) (cert := cidWitness a) (n := 240 * (v.length+2))
        (cidReturn d) (cidWitness d) path' (bound _)
    exact ⟨log,u,u',path,rebound,h,h',fun charge => bound (cidCharge charge)⟩
  · exact cidField (k := j) e f z w g g' rest layout ctx left right start pub ok ok' sz value fresh

end Quic.TPRead.RISCV64
