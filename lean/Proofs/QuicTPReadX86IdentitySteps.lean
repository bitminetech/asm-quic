import Proofs.QuicTPReadX86CIDField
import Proofs.QuicTPReadX86Numeric
import Proofs.QuicTPReadRebind
import Proofs.QuicTPReadIteration

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


variable {q q' : Pending} {y : Wire} {d : Invocation os} {k : Load os.profile}

theorem identitySteps (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (g : CIDGrant a) (g' : CIDGrant d) (rest : Children Cpu)
    (layout : a.b = d.b) (ctx : PublicContext (peerContext a) (peerContext d)) :
  ∀ {s t cur wire y q q' key v w xs ys},
    LoopAt a s 108 cur wire q → LoopAt d t 108 cur y q' →
    erase q = erase q' → PublicWire (peerContext a) (peerContext d) wire y →
    field wire = some (key,v,xs) → field y = some (key,w,ys) →
    v.length = w.length → publicValue (peerContext a) key v = publicValue (peerContext d) key w →
    withoutToken q key →
    ∃ log : List (Observation (Sum (List Quic.Vget.TraceEvent) (Sum CIDTrace rest.Log))), ∃ u u',
      Route engine os.profile a.b (decodedChildren a (cidChildren a rest)) log s u ∧
      Route engine os.profile d.b (decodedChildren d (cidChildren d rest)) log t u' ∧
      AfterField a u xs (accept (peerContext a) q key v) ∧
      AfterField d u' ys (accept (peerContext d) q' key w) ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge (cidCharge charge)) log ≤ 240 * (v.length + 2) := by
  intro s t cur wire y q q' key v val xs ys left right start pub ok ok' sz value kind
  rcases handled kind with basic|⟨j,rfl,fresh⟩
  · obtain ⟨log,u,u',path,path',h,h',bound⟩ :=
      numericSteps e f z w (cidChildren a rest) layout ctx left right start pub ok ok' sz value basic
    have rebound : Route engine os.profile d.b (decodedChildren d (cidChildren d rest)) log t u' :=
      Route.rebindCID (rest := rest) (run := decoderReturn d) (witness := decoderWitness d)
        (old := cidReturn a) (cert := cidWitness a) (n := 240 * (v.length+2))
        (cidReturn d) (cidWitness d) path' (bound _)
    exact ⟨log,u,u',path,rebound,h,h',fun charge => bound (cidCharge charge)⟩
  · exact cidField (k := j) e f z w g g' rest layout ctx left right start pub ok ok' sz value fresh

end Quic.TPRead.X86_64
