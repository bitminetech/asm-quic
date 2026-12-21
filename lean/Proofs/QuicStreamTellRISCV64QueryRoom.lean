import Proofs.QuicStreamTellRISCV64RoomBack
import Proofs.QuicStreamTellRoomSource

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

def queryLog (a : Invocation) (j : NoticeSite) (rest : Children RAMMachine) (log : RoomLog) :
    List (Observation (roomChildren a rest).Log) :=
  ((roomSetupLog a.b j ++ [callEvent a.b j.roomCall]).map Observation.step) ++
    [.nested .room (.inl log)]

theorem queryRoom (e : Loaded l a) (z : RoomImage a) (rest : Children RAMMachine)
    (act : Active l a s (roomStart j))
    (source : RoomSource a.b m q state)
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (saved : (reserveSlot .linuxRV,BitVec.ofNat 64 q.reserve) ∈ slots)
    (fresh : ∀ d ∈ slots.map Prod.fst, sharedOffset .linuxRV+8 ≤ d ∨ d+8 ≤ sharedOffset .linuxRV) :
    ∃ log t, Route engine .linuxRV a.b (roomChildren a rest) (queryLog a j rest log) s t ∧
      Active l a t (callOffset j.roomCall + 4) ∧
      Installed .linuxRV a.b m (bytes a t)
        ((sharedOffset .linuxRV,BitVec.ofNat 64 (room q state))::slots) ∧
      (∀ v, HasWord s 19 v → HasWord t 19 v) ∧ (∀ v, HasWord s 20 v → HasWord t 20 v) ∧
      log.length ≤ 12 ∧ ∃ u, RoomSeen a j.index u t log := by
  obtain ⟨v,setup,args,mem,preserved⟩ := setupRoom e act
  have keep : Installed .linuxRV a.b m (bytes a v) slots := by rw [mem];exact bank
  have dest : (a.b.child j.roomCall.kind).toNat % 4 = 0 := by rw [j.roomKind];exact z.aligned
  obtain ⟨step,launched⟩ := launch j.roomCall e args.active keep dest
  have ready := args.start e launched
  obtain ⟨log,t,child,done,seen⟩ := ready.execute e z (source.fields e.geometry launched.bank saved) rest
  have back := args.back e launched done
  have result := launched.bank.push e.geometry (roomFit _) (by decide) fresh done.written
  have reg1 (w : Address) (h : HasWord s 19 w) : HasWord t 19 w := by
    have h' := preserved _ _ h (by decide) (by decide) (by decide)
    unfold HasWord
    rw [done.keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h'.callKeep (by decide)
  have reg2 (w : Address) (h : HasWord s 20 w) : HasWord t 20 w := by
    have h' := preserved _ _ h (by decide) (by decide) (by decide)
    unfold HasWord
    rw [done.keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h'.callKeep (by decide)
  refine ⟨log,t,?_,back,result,reg1,reg2,done.bound,_,seen⟩
  exact (Route.block (c := roomChildren a rest) (setup.append step)
    ((roomSetupScope e j).append (callScope e j.roomCall))).append child

end Quic.StreamTell.RISCV64
