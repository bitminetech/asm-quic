import Proofs.QuicTPReadRISCV64Staged
import Proofs.QuicTPReadRISCV64IdentitySteps
import Proofs.QuicTPReadScan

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

theorem allSteps (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (g : CIDGrant a) (g' : CIDGrant d) (cp : CopyGrant a) (cp' : CopyGrant d)
    (layout : a.b = d.b) (ctx : PublicContext (peerContext a) (peerContext d)) :
  ∀ {s t cur wire y q q' key v w xs ys},
    LoopAt l a s 66 cur wire q → LoopAt k d t 66 cur y q' →
    erase q = erase q' → PublicWire (peerContext a) (peerContext d) wire y →
    field wire = some (key,v,xs) → field y = some (key,w,ys) →
    v.length = w.length → publicValue (peerContext a) key v = publicValue (peerContext d) key w →
    ∃ log : List (Observation Trace), ∃ u u',
      Route engine .linuxRV a.b (readerChildren a) log s u ∧
      Route engine .linuxRV d.b (readerChildren d) log t u' ∧
      AfterField l a u xs (accept (peerContext a) q key v) ∧
      AfterField k d u' ys (accept (peerContext d) q' key w) ∧
      cost charge log ≤ 240 * (v.length + 2) := by
  intro s t cur wire y q q' key v val xs ys left right start pub ok ok' sz value
  by_cases handled : withoutToken q key
  · obtain ⟨log,u,u',path,path',h,h',bound⟩ :=
      identitySteps e f z w g g' (copyChildren a) layout ctx left right start pub ok ok' sz value handled
    have rebound : Route engine .linuxRV d.b (readerChildren d) log t u' :=
      Route.rebindCopy (run := decoderReturn d) (witness := decoderWitness d)
        (cid := cidReturn d) (cert := cidWitness d) (old := copyReturn a) (check := copyWitness a)
        (n := 240 * (v.length+2)) (copyReturn d) (copyWitness d) path' (bound _)
    exact ⟨log,u,u',path,rebound,h,h',bound List.length⟩
  have pair : key = 2 ∧ key ∉ q.seen := by simpa [withoutToken] using handled
  obtain ⟨rfl,fresh⟩ := pair
  exact tokenField e f z w cp cp' layout ctx left right start pub ok ok' sz fresh

end Quic.TPRead.RISCV64
