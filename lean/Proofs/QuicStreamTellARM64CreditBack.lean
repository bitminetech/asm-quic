import Proofs.QuicStreamTellARM64CreditFrame
import Proofs.QuicStreamTellARM64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Arm64.State}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

theorem creditBack {log : CreditLog} (e : Loaded l a) (act : Active a s (callOffset .credit)) :
    let u := invoke a.b .credit s
    AtCredit a m u → creditWitness a u t log →
    creditPublic a u = creditKey os.profile a.b a.calls q state →
    Quic.StreamCredit.Completed (Quic.StreamCredit.ARM64.registered (creditOS os)) (creditLoad os (a.calls (creditSite os.profile))) u log t →
      Active a t (callOffset .credit + 4) := by
  intro u k w key done
  have saved := creditFrame e k w key done
  obtain ⟨pc,live,regs,rest⟩ := done.abi
  rw [creditResume] at pc
  have link : resume a.b .credit = continuation (a.calls (creditSite os.profile)) := resume_eq e _
  rw [← link] at pc
  have sp := congrArg Arm64.State.sp rest
  have vec := congrArg Arm64.State.vregs rest
  exact ⟨saved,pc,sp.trans act.sp,
    (regs 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.arena,(regs 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.actions,
    (regs 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.stream,(regs 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.connection,
    (regs 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.freed,live,vec.trans act.vectors,
    (regs 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans act.platform⟩

end Quic.StreamTell.ARM64
