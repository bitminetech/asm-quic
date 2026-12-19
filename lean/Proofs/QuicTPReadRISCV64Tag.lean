import Proofs.QuicTPReadRISCV64TagStart
import Proofs.QuicTPReadMalformed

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

variable {q : Pending}

def tagLog (α : Type) (b : Buffers) (cur : Address) (wire : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  ((guardLog b).map Observation.step ++ (tagMoves b).map Observation.step) ++
    windowLog α .tag b cur wire

theorem tagLog_public (α : Type) (b : Buffers) (cur : Address) (x y : Wire)
    (span : x.length = y.length) (head : Quic.TPRead.width x = Quic.TPRead.width y) :
    tagLog α b cur x = tagLog α b cur y := by
  rw [tagLog,tagLog,windowLog_public α .tag b cur x y span head]

theorem readTag (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (h : LoopAt l a s 66 cur wire q) (ne : wire ≠ []) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (tagLog rest.Log a.b cur wire) s t ∧
      LoopAt l a t 134 cur wire q ∧ HasWord t 10 (decodedStatus wire) ∧
      (∃ m, Reply .linuxRV a.b m (bytes a t) cur a.b.stop wire) ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (tagLog rest.Log a.b cur wire) ≤ 132 := by
  let c := decodedChildren a rest
  obtain ⟨u,r,guarded⟩ := loopGuard e h c
  rw [if_neg (show wire.length ≠ 0 by simpa using ne)] at guarded
  obtain ⟨v,d,ready,src,bound⟩ := tagStart e c guarded
  have seg := (ready.mem.current e.geometry).segment
  obtain ⟨t,path,back,costBound⟩ := decodeWindow .tag e z rest seg ne
    ready.pc ready.sp src bound
  refine ⟨t,(r.append d).append path,ready.back e back,back.status,⟨_,back.reply⟩,?_⟩
  intro charge
  rw [tagLog,costAppend,costAppend,costSteps,costSteps]
  have small : (guardLog a.b).length + (tagMoves a.b).length = 3 := rfl
  have := costBound charge
  omega

end Quic.TPRead.RISCV64
