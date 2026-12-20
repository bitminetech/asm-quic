import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64ResumeReader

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

noncomputable def readLog (α : Type) (b : Buffers) (calls : Calls .linuxRV)
    (ring : Load .linuxRV) (fit : representable b.q) (es : ReaderLog) :=
  lengthLog (Sum ReaderLog α) b calls ring fit ++ (readerArgsLog b).map Observation.step ++
    [.step (callEvent b .reader)] ++ [.nested .payload (.inr (.inr (.inr (.inl es))))]

theorem throughReader (e : Loaded l a) (gate : GateImage a ring) (z : PutImage a) (size : LengthImage a)
    (image : ReaderImage a) (rest : Children RAMMachine) (charge : rest.Log → Nat)
    (allowed : admitted a.b.q = true) (fit : representable a.b.q) (data : ¬empty a.b.q)
    (room : minimum a.b.q fit ≤ a.b.q.room) :
    reachesReader a.b.q fit ∧
    ∃ t es, let log := readLog rest.Log a.b a.calls ring fit es
      Route engine .linuxRV a.b
        (gateChildren a ring (varintChildren a z (lengthChildren a (readerChildren a rest))))
        log a.initial t ∧ ReturnedReader l a fit t es ∧
      cost (gateCharge (varintCharge (lengthCharge .linuxRV (readerCharge charge)))) log ≤ 288 + es.length := by
  obtain ⟨reach,u,head,h,bound⟩ := throughLength e gate z size (readerChildren a rest)
    (readerCharge charge) allowed fit data room
  obtain ⟨v,stage,ready⟩ := readerArgs e h
  obtain ⟨step,live⟩ := enterReader e image ready
  obtain ⟨t,es,run,back⟩ := live.invoke e image z ring rest reach
  refine ⟨reach,t,es,((head.append (.block stage (readerArgsScope e))).append
    (.block step (callScope e .reader))).append run,resumeReader e reach ready live back,?_⟩
  have len : (readerArgsLog a.b).length ≤ 11 := Nat.le_of_ble_eq_true rfl
  dsimp only [readLog]
  rw [costAppend,costAppend,costAppend,costSteps]
  change _ + (readerArgsLog a.b).length + 1 + es.length ≤ _
  change cost (gateCharge (varintCharge (lengthCharge .linuxRV (readerCharge charge))))
    (lengthLog (Sum ReaderLog rest.Log) a.b a.calls ring fit) ≤ 276 at bound
  omega

end Quic.StreamFrame.RISCV64
