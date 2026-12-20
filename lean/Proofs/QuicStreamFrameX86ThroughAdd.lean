import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86AddBack

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {fit : representable a.b.q}

abbrev Nested (α : Type) := Sum MayElicit.Contract.Observations
  (Sum PutLog (Sum Quic.Put24.Contract.Public (Sum ReaderLog (Sum AddLog α))))

def nestedCost {α : Type} (p : Profile) (charge : α → Nat) : Nested α → Nat :=
  gateCharge (varintCharge (lengthCharge p (readerCharge (addCharge charge))))

def appendLog (α : Type) (p : Profile) (b : Buffers) (fit : representable b.q) : List (Observation (Nested α)) :=
  (headerLog p b fit).map Observation.step ++
    (recordLog p b).map Observation.step ++
    [.step (callEvent p b .addRef)] ++
    [.nested .append (.inr (.inr (.inr (.inr (.inl (addLog p b))))))]

theorem appendCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (fit : representable b.q) :
    cost (nestedCost p charge) (appendLog α p b fit) ≤ 140 := by
  have header := headerCost p b fit
  rw [appendLog,costAppend,costAppend,costAppend,costSteps,costSteps]
  change (headerLog p b fit).length + 13 + 1 + 12 ≤ 140
  omega

theorem throughAdd (e : Loaded l a) (ring : Load os.profile) (img : AddImage a)
    (rest : Children Cpu) (checked : CheckedReader a fit s 0)
    (reach : reachesReader a.b.q fit) :
    ∃ t, Route engine os.profile a.b
        (gateChildren a ring (varintChildren a (lengthChildren a (readerChildren a (addChildren a rest)))))
        (appendLog rest.Log os.profile a.b fit) s t ∧ AfterAdd a fit t := by
  obtain ⟨u,header,h⟩ := writeHeader e checked reach
  obtain ⟨v,stores,ready⟩ := stageRecord e h
  obtain ⟨step,live⟩ := enterAdd e img.target ready
  obtain ⟨t,run,proof,unique⟩ := live.run e img rest
  refine ⟨t,((Route.block header (headerScope e reach)).append
    (.block stores (recordScope e)) |>.append (.block step (callScope e .addRef))).append
    (.call .append (Call.addRef.present _) (congrArg some live.pc) run proof unique),live.back e img run⟩

end Quic.StreamFrame.X86_64
