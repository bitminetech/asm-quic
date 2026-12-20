import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64AddBack

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {fit : representable a.b.q}

abbrev Nested (α : Type) := Sum MayElicit.Contract.Observations
  (Sum PutLog (Sum Quic.Put24.Contract.Public (Sum ReaderLog (Sum AddLog α))))

def nestedCost {α : Type} (p : Quic.Put24.Contract.Profile) (charge : α → Nat) : Nested α → Nat :=
  gateCharge (varintCharge (lengthCharge p (readerCharge (addCharge charge))))

def appendLog (α : Type) (b : Buffers) (fit : representable b.q) : List (Observation (Nested α)) :=
  (headerLog b fit).map Observation.step ++
    (recordLog b).map Observation.step ++
    [.step (callEvent b .addRef)] ++
    [.nested .append (.inr (.inr (.inr (.inr (.inl (addLog b))))))]

theorem appendCost {α : Type} (charge : α → Nat) (b : Buffers) (fit : representable b.q) :
    cost (nestedCost .linuxRV charge) (appendLog α b fit) ≤ 140 := by
  have header := headerCost b fit
  rw [appendLog,costAppend,costAppend,costAppend,costSteps,costSteps]
  change (headerLog b fit).length + 13 + 1 + 12 ≤ 140
  omega

theorem throughAdd (e : Loaded l a) (ring : Load .linuxRV) (z : PutImage a) (img : AddImage a)
    (rest : Children RAMMachine) (checked : CheckedReader l a fit s 0)
    (reach : reachesReader a.b.q fit) :
    ∃ t, Route engine .linuxRV a.b
        (gateChildren a ring (varintChildren a z (lengthChildren a (readerChildren a (addChildren a rest)))))
        (appendLog rest.Log a.b fit) s t ∧ AfterAdd l a fit t := by
  obtain ⟨u,header,h⟩ := writeHeader e checked reach
  obtain ⟨v,stores,ready⟩ := stageRecord e h
  obtain ⟨step,live⟩ := enterAdd e img.aligned ready
  obtain ⟨run,proof,unique⟩ := live.run e img rest
  refine ⟨_,((Route.block header (headerScope e reach)).append
    (.block stores (recordScope e)) |>.append (.block step (callScope e .addRef))).append
    (.call .append (Call.addRef.present _) live.pc run proof unique),live.back e img⟩

end Quic.StreamFrame.RISCV64
