import Proofs.QuicTPReadX86TagStart
import Proofs.QuicTPReadMalformed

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

variable {q : Pending}

def tagLog (α : Type) (p : Profile) (b : Buffers) (cur : Address) (wire : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  ((guardLog b).map Observation.step ++ (tagMoves b).map Observation.step) ++
    windowLog α .tag p b cur wire

theorem tagLog_public (α : Type) (p : Profile) (b : Buffers) (cur : Address) (x y : Wire)
    (span : x.length = y.length) (head : Quic.TPRead.width x = Quic.TPRead.width y) :
    tagLog α p b cur x = tagLog α p b cur y := by
  rw [tagLog,tagLog,windowLog_public α .tag p b cur x y span head]

theorem readTag (e : Loaded l a) (z : DecoderGrant a) (rest : Children Cpu)
    (h : LoopAt a s 108 cur wire q) (ne : wire ≠ []) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (tagLog rest.Log os.profile a.b cur wire) s t ∧
      LoopAt a t 201 cur wire q ∧ t.regs.rax = decodedStatus wire ∧
      (∃ m, Reply os.profile a.b m (bytes t.mem) cur a.b.stop wire) ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (tagLog rest.Log os.profile a.b cur wire) ≤ 132 := by
  let c := decodedChildren a rest
  obtain ⟨u,r,guarded⟩ := loopGuard e h c
  rw [if_neg (show wire.length ≠ 0 by simpa using ne)] at guarded
  obtain ⟨v,d,ready,src,bound⟩ := tagStart e c guarded
  have seg := (ready.mem.current e.geometry).segment
  obtain ⟨t,path,back,costBound⟩ := decodeWindow .tag e z rest seg ne
    ready.frame ready.live ready.pc ready.sp src bound ready.df
  refine ⟨t,(r.append d).append path,ready.back e back,back.status,⟨_,back.reply⟩,?_⟩
  intro charge
  rw [tagLog,costAppend,costAppend,costSteps,costSteps]
  have small : (guardLog a.b).length + (tagMoves a.b).length = 4 := rfl
  have := costBound charge
  omega

end Quic.TPRead.X86_64
