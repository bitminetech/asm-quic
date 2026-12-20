import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64ResumeReader

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

noncomputable def readLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p)
    (ring : Load p) (fit : representable b.q) (es : ReaderLog) :=
  lengthLog (Sum ReaderLog α) p b calls ring fit ++ (readerArgsLog p b).map Observation.step ++
    [.step (callEvent b .reader)] ++ [.nested .payload (.inr (.inr (.inr (.inl es))))]

theorem throughReader (e : Loaded l a) (gate : GateImage a ring) (z : PutImage a) (size : LengthImage a)
    (image : ReaderImage a) (rest : Children Arm64.State) (charge : rest.Log → Nat)
    (allowed : admitted a.b.q = true) (fit : representable a.b.q) (data : ¬empty a.b.q)
    (room : minimum a.b.q fit ≤ a.b.q.room) :
    reachesReader a.b.q fit ∧
    ∃ t es, let log := readLog rest.Log os.profile a.b a.calls ring fit es
      Route engine os.profile a.b
        (gateChildren a ring (varintChildren a (lengthChildren a (readerChildren a rest))))
        log a.initial t ∧ ReturnedReader a fit t es ∧
      cost (gateCharge (varintCharge (lengthCharge os.profile (readerCharge charge)))) log ≤ 288 + es.length := by
  obtain ⟨reach,u,head,h,bound⟩ := throughLength e gate z size (readerChildren a rest)
    (readerCharge charge) allowed fit data room
  obtain ⟨v,stage,ready⟩ := readerArgs e h
  obtain ⟨step,live⟩ := enterReader e ready
  obtain ⟨t,es,run,back⟩ := live.invoke e image ring rest reach
  refine ⟨reach,t,es,((head.append (.block stage (readerArgsScope e))).append
    (.block step (callScope e .reader))).append run,resumeReader e reach ready live back,?_⟩
  have len : (readerArgsLog os.profile a.b).length ≤ 11 := Nat.le_of_ble_eq_true rfl
  dsimp only [readLog]
  rw [costAppend,costAppend,costAppend,costSteps]
  change _ + (readerArgsLog os.profile a.b).length + 1 + es.length ≤ _
  change cost (gateCharge (varintCharge (lengthCharge os.profile (readerCharge charge))))
    (lengthLog (Sum ReaderLog rest.Log) os.profile a.b a.calls ring fit) ≤ 276 at bound
  omega

end Quic.StreamFrame.ARM64
