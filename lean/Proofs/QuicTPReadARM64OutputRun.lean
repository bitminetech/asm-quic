import Proofs.QuicTPReadARM64OutputWord

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}



def commitLog (p : Profile) (b : Buffers) (present : Bool) :=
  publishLog p b ++ publishTokenLog p b present ++ txLog b ++ finishLog p b

theorem commitBound (p : Profile) (b : Buffers) (present : Bool) :
    (commitLog p b present).length ≤ 40 := by
  cases present <;> exact Nat.le_of_ble_eq_true rfl

theorem commitRun (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 1108 a.b.stop [] q) :
    ∃ t, Route engine os.profile a.b c
      ((commitLog os.profile a.b q.token.isSome).map Observation.step) s t ∧
      restores a t ∧ reg t 0 = 0 ∧ Framed a t ∧
      Published a.b (bytes a.initial.mem) (bytes t.mem) q := by
  obtain ⟨_,r0,h0⟩ := publishLimits e c h
  obtain ⟨_,r1,h1,before⟩ := publishToken e c h0
  obtain ⟨u,r2,h2,result⟩ := transmit e c h1 before
  obtain ⟨t,r3,abi,zero,same⟩ := success e c h2
  refine ⟨t,?_,abi,zero,?_,?_⟩
  · simp only [commitLog,List.map_append]
    exact ((r0.append r1).append r2).append r3
  · unfold Framed;rw [same];exact h2.frame
  · rw [same];exact result

end Quic.TPRead.ARM64
