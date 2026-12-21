import Proofs.QuicOnAckARM64RecordBack

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


def recordRoute (α : Type) (a : Invocation os) (k : Pass) :
    List (Observation (Sum SpaceLog (Sum RecordLog α))) :=
  [Observation.step (callEvent a.b k.call),.nested .recordAt (.inr (.inl (recordTrace os.profile a.b k)))]

theorem lookupRecord (e : Loaded l a) (z : RecordImage a) (rest : Children Arm64.State)
    {q : Request} {m : Bytes} {slots : List (Nat × Address)} (k : Pass)
    {i : Address} (scan : Scannable a.b m i)
    (act : Active a q s (callOffset k.call))
    (bank : Installed os.profile a.b m (bytes s.mem) (recordSlots (os := os) slots i))
    (fresh : ∀ d ∈ slots.map Prod.fst, 152+8 ≤ d ∨ d+8 ≤ 152)
    (conn : reg s 0 = a.b.connection)
    (arg : reg s 1 = (recordIn os.profile a.b))
    (out : reg s 2 = (recordOut os.profile a.b)) :
    ∃ t, Route engine os.profile a.b (spaceChildren a (recordChildren a rest)) (recordRoute rest.Log a k) s t ∧
      Active a q t (callOffset k.call + 4) ∧
      Installed os.profile a.b m (bytes t.mem) ((152,(recordInput a.b m i).word)::slots) ∧
      reg t 24 = reg s 24 ∧ reg t 25 = reg s 25 ∧ reg t 26 = reg s 26 := by
  obtain ⟨edge,child⟩ := enterRecord (k := k) e act bank conn arg out
  obtain ⟨t,call,ev⟩ := child.run e z scan rest
  exact ⟨t,.append (.block edge (callScope e k.call)) call,recordBack act e fresh child ev⟩

end Quic.OnAck.ARM64
