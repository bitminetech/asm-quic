import Proofs.QuicTPReadARM64TokenExit
import Expected.QuicTPReadARM64Copy
import Proofs.QuicTPReadCopyRoute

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


def CheckedAt (a : Invocation os) (s : Arm64.State) : Option Pending → Prop
  | none => AtError a s
  | some q => LoopAt a s 1108 a.b.stop [] q

theorem checkedAtEnd (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 92 a.b.stop [] q)
    {server retry : Bool} (role : (peerContext a).server = server) (flag : (peerContext a).retried = retry) :
    ∃ t, Route engine os.profile a.b c ((requiredLog a.b q.seen server retry).map Observation.step) s t ∧
      CheckedAt a t (checked (peerContext a) (some q)) := by
  obtain ⟨u,path,done⟩ := required e c h role flag
  subst server retry
  refine ⟨u,path,?_⟩
  change LoopAt a u (if complete (peerContext a) q then 1108 else 1204) _ _ _ at done
  change CheckedAt a u (if complete (peerContext a) q then some q else none)
  split at done <;> simp only [*,if_true,if_false]
  · exact done
  · exact ⟨_,_,_,done⟩

end Quic.TPRead.ARM64
