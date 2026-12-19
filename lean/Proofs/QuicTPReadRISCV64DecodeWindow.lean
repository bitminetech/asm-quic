import Proofs.QuicTPReadRISCV64Back
import Proofs.QuicTPReadCharge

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

def windowLog (α : Type) (k : ReadKind) (b : Buffers) (cur : Address) (wire : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  (enterLog k b cur wire).map Observation.step ++ [.nested .varint (.inl (varintLog b wire))]

theorem windowLog_public (α : Type) (k : ReadKind) (b : Buffers) (cur : Address) (x y : Wire)
    (span : x.length = y.length) (head : Quic.TPRead.width x = Quic.TPRead.width y) :
    windowLog α k b cur x = windowLog α k b cur y := by
  rw [windowLog,windowLog,enterLog_public k b cur x y span,varintLog_public b x y span head]

theorem windowCost {α : Type} (charge : α → Nat) (k : ReadKind) (b : Buffers)
    (cur : Address) (wire : Wire) (budget : (varintLog b wire).length ≤ 67) :
    cost (decoderCharge charge) (windowLog α k b cur wire) ≤ 128 := by
  have size : (window wire).length ≤ 8 := by rw [copy_size];omega
  have per : ∀ i, (byteLog k b cur i).length = 6 := fun _ => rfl
  rw [windowLog,costDecoder,enterLog,stageLog]
  simp only [List.length_append,copyLog_length _ per]
  have one : (testLog k b).length = 1 := rfl
  have two : (setupLog k b wire).length ≤ 8 := by
    rw [setupLog,chooseLog]
    split
    · exact (show 7 ≤ 8 by decide)
    · exact Nat.le_refl _
  have three : (passLog k b).length = 3 := rfl
  have four : (invokeLog k b).length = 1 := rfl
  omega

theorem decodeWindow (k : ReadKind) (e : Loaded l a) (z : DecoderGrant a)
    (rest : Children RAMMachine)
    (seg : Segment a.b (bytes a s) cur last wire) (ne : wire ≠ [])
    (pc : At (a := a) l s (readOffset k))
    (sp : HasWord s 2 (a.b.fp .linuxRV)) (src : HasWord s 10 cur) (bound : HasWord s 11 last) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (windowLog rest.Log k a.b cur wire) s t ∧
      Back l a k s t cur last wire ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (windowLog rest.Log k a.b cur wire) ≤ 128 := by
  obtain ⟨u,setupPath,h⟩ := enter k e (decodedChildren a rest) seg ne pc sp src bound
  obtain ⟨t,path,budget,_,d,ret,mem⟩ := h.execute e z rest
  exact ⟨t,setupPath.append path,h.back e z ret mem,fun charge => windowCost charge k a.b cur wire budget⟩

end Quic.TPRead.RISCV64
