import Proofs.QuicStreamTellARM64RoomBack
import Proofs.QuicStreamTellRoomSource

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

def queryLog (a : Invocation os) (j : NoticeSite) (rest : Children Arm64.State) (log : RoomLog) :
    List (Observation (roomChildren a rest).Log) :=
  ((roomSetupLog a.b j ++ [callEvent a.b j.roomCall]).map Observation.step) ++
    [.nested .room (.inl log)]

theorem queryRoom (e : Loaded l a) (z : RoomImage a) (rest : Children Arm64.State)
    (act : Active a s (roomStart j))
    (source : RoomSource a.b m q state)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (saved : (reserveSlot os.profile,BitVec.ofNat 64 q.reserve) ∈ slots)
    (fresh : ∀ d ∈ slots.map Prod.fst, sharedOffset os.profile+8 ≤ d ∨ d+8 ≤ sharedOffset os.profile) :
    ∃ log t, Route engine os.profile a.b (roomChildren a rest) (queryLog a j rest log) s t ∧
      Active a t (callOffset j.roomCall + 4) ∧
      Installed os.profile a.b m (bytes t.mem)
        ((sharedOffset os.profile,BitVec.ofNat 64 (room q state))::slots) ∧
      reg t 21 = reg s 21 ∧ reg t 22 = reg s 22 ∧
      log.length ≤ 12 ∧ ∃ u, RoomSeen a j.index u t log := by
  obtain ⟨v,setup,args,mem,first,second,_⟩ := setupRoom e act
  have keep : Installed os.profile a.b m (bytes v.mem) slots := by rw [mem];exact bank
  obtain ⟨step,launched⟩ := launch j.roomCall e args.active keep
  have ready := args.start e launched
  obtain ⟨log,t,child,done,seen⟩ := ready.execute e z (source.fields e.geometry launched.bank saved) rest
  have back := args.back e launched done
  have result := launched.bank.push e.geometry (roomFit _) (by cases os <;> decide) fresh done.written
  have reg1 : reg t 21 = reg s 21 := (done.keep 21 (by decide) (by decide) (by decide)).trans first
  have reg2 : reg t 22 = reg s 22 := (done.keep 22 (by decide) (by decide) (by decide)).trans second
  refine ⟨log,t,?_,back,result,reg1,reg2,done.bound,_,seen⟩
  exact (Route.block (c := roomChildren a rest) (setup.append step)
    ((roomSetupScope e j).append (callScope e j.roomCall))).append child

end Quic.StreamTell.ARM64
