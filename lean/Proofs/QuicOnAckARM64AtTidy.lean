import Proofs.QuicOnAckARM64PrepareTidy
import Expected.QuicOnAckARM64TidyEnv

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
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
variable {m : Bytes}

open Quic.TPWrite.ARM64 (read_word)
open Arm64
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {slots : List (Nat × Address)} {t : Arm64.State}

structure TidyStart (a : Invocation os) (r : Ring) (n : Nat) (m : Bytes)
    (slots : List (Nat × Address)) (s : Arm64.State) : Prop extends Launched a m slots .tidy s where
  metadata : reg s 0 = a.b.connection+2200
  records : reg s 1 = recordBase a.b r
  shape : RingView a.b m r n
  headValid : r.head < r.capacity

variable {q : Request}

theorem enterTidy (e : Loaded l a) (h : Active a q s (callOffset .tidy))
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (args : TidyRegs a r s) (shape : RingView a.b m r n) (headValid : r.head < r.capacity) :
    let t := invoke a.b .tidy s
    Path engine os.profile a.b [callEvent a.b .tidy] s t ∧ TidyStart a r n m slots t := by
  intro t
  have start := launch .tidy e h bank
  exact ⟨start.1,start.2,args.metadata,args.records,shape,headValid⟩

end Quic.OnAck.ARM64
