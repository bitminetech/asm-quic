import Proofs.QuicTPReadX86Staging
import Proofs.QuicTPReadX86IdentitySteps
import Proofs.QuicTPReadScan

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

theorem allSteps (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (g : CIDGrant a) (g' : CIDGrant d) (cp : CopyGrant a) (cp' : CopyGrant d)
    (layout : a.b = d.b) (ctx : PublicContext (peerContext a) (peerContext d)) :
  ∀ {s t cur wire y q q' key v w xs ys},
    LoopAt a s 108 cur wire q → LoopAt d t 108 cur y q' →
    erase q = erase q' → PublicWire (peerContext a) (peerContext d) wire y →
    field wire = some (key,v,xs) → field y = some (key,w,ys) →
    v.length = w.length → publicValue (peerContext a) key v = publicValue (peerContext d) key w →
    ∃ log : List (Observation Trace), ∃ u u',
      Route engine os.profile a.b (readerChildren a) log s u ∧
      Route engine os.profile d.b (readerChildren d) log t u' ∧
      AfterField a u xs (accept (peerContext a) q key v) ∧
      AfterField d u' ys (accept (peerContext d) q' key w) ∧
      cost charge log ≤ 240 * (v.length + 2) := by
  intro s t cur wire y q q' key v val xs ys left right start pub ok ok' sz value
  by_cases handled : withoutToken q key
  · obtain ⟨log,u,u',path,path',h,h',bound⟩ :=
      identitySteps e f z w g g' (copyChildren a) layout ctx left right start pub ok ok' sz value handled
    have rebound : Route engine os.profile d.b (readerChildren d) log t u' :=
      Route.rebindCopy (run := decoderReturn d) (witness := decoderWitness d)
        (cid := cidReturn d) (cert := cidWitness d) (old := copyReturn a) (check := copyWitness a)
        (n := 240 * (v.length+2)) (copyReturn d) (copyWitness d) path' (bound _)
    exact ⟨log,u,u',path,rebound,h,h',bound List.length⟩
  have pair : key = 2 ∧ key ∉ q.seen := by simpa [withoutToken] using handled
  obtain ⟨rfl,fresh⟩ := pair
  exact tokenField e f z w cp cp' layout ctx left right start pub ok ok' sz fresh

end Quic.TPRead.X86_64
