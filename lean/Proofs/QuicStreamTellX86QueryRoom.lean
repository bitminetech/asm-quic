import Proofs.QuicStreamTellX86RoomBack
import Proofs.QuicStreamTellRoomSource

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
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
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

def queryLog (a : Invocation os) (j : NoticeSite) (rest : Children Cpu) (log : RoomLog) :
    List (Observation (roomChildren a rest).Log) :=
  ((roomSetupLog a.b j ++ [callEvent os.profile a.b j.roomCall]).map Observation.step) ++
    [.nested .room (.inl log)]

theorem queryRoom (e : Loaded l a) (z : RoomImage a) (rest : Children Cpu)
    (act : Active a s (roomStart j))
    (source : RoomSource a.b m q state)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (saved : (reserveSlot os.profile,BitVec.ofNat 64 q.reserve) ∈ slots)
    (fresh : ∀ d ∈ slots.map Prod.fst, sharedOffset os.profile+8 ≤ d ∨ d+8 ≤ sharedOffset os.profile) :
    ∃ log t, Route engine os.profile a.b (roomChildren a rest) (queryLog a j rest log) s t ∧
      Active a t (callOffset j.roomCall + 5) ∧
      Installed os.profile a.b m (bytes t.mem)
        ((sharedOffset os.profile,BitVec.ofNat 64 (room q state))::slots) ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      log.length ≤ 12 ∧ ∃ u, RoomSeen a j.index u t log := by
  obtain ⟨v,setup,args,mem,first,second⟩ := setupRoom e act
  have keep : Installed os.profile a.b m (bytes v.mem) slots := by rw [mem];exact bank
  have dest : canonical (a.b.child j.roomCall.kind) = true := by
    rw [j.roomKind]
    apply (z.executable _ _).2
    change _ ≤ _ ∧ _ < _ + Room.X86_64.byteImage.length
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by decide)⟩
  obtain ⟨step,launched⟩ := launch j.roomCall e args.active keep dest
  have ready := args.start e launched
  obtain ⟨log,t,child,done,seen⟩ := ready.execute e z (source.fields e.geometry launched.bank saved) rest
  have back := args.back e launched done
  have result := launched.bank.push e.geometry (roomFit _) (by cases os <;> decide) fresh done.written
  have kept := done.keep
  simp only [Room.X86_64.nonvolatile,Prod.mk.injEq] at kept
  obtain ⟨_,_,h12,h13,_,_⟩ := kept
  have reg1 : t.regs.r12 = s.regs.r12 := h12.trans first
  have reg2 : t.regs.r13 = s.regs.r13 := h13.trans second
  refine ⟨log,t,?_,back,result,reg1,reg2,done.bound,_,seen⟩
  exact (Route.block (c := roomChildren a rest) (setup.append step)
    ((roomSetupScope e j).append (callScope e j.roomCall))).append child

end Quic.StreamTell.X86_64
