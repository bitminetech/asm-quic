import Proofs.QuicRefAckedARM64Admit
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




theorem lookup_unique {base : Address} {u : State}
    {es fs : List RefStream.Registered.TraceEvent}
    (left : RefStream.ARM64.Fetched (RefStream.ARM64.program base) s es t)
    (right : RefStream.ARM64.Fetched (RefStream.ARM64.program base) s fs u)
    (len : es.length = fs.length) : t = u ∧ es = fs := by
  induction left generalizing fs u with
  | done => cases right <;> simp_all
  | next _ op _ ih =>
    cases right with
    | done => simp at len
    | next _ other tail =>
      cases Option.some.inj (op.symm.trans other)
      obtain ⟨rfl,rfl⟩ := ih tail (Nat.succ.inj len)
      exact ⟨rfl,rfl⟩

theorem FindRun.unique {u : State} {es fs : List RefStream.Registered.TraceEvent}
    (left : FindRun l s es t) (right : FindRun l s fs u) : t = u ∧ es = fs :=
  lookup_unique left.2.2 right.2.2 (left.2.1.trans right.2.1.symm)

end Quic.RefAcked.ARM64
