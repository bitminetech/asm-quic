import Proofs.QuicStreamTellARM64Gap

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

theorem emptyFront (e : Loaded l a) (act : Active a s receivePC)
    (src : Front a.b m state) (empty : state.queue = [])
    (bank : Installed os.profile a.b m (bytes s.mem) slots) :
    ∃ t, Path engine os.profile a.b (headLog a.b) s t ∧
      Active a t finalPC ∧ Installed os.profile a.b m (bytes t.mem) slots := by
  have head := src.headWord e.geometry bank
  rw [empty] at head
  obtain ⟨t,path,same,ready,_⟩ := loadHead e act head
  exact ⟨t,path,ready,by rw [same];exact bank⟩

def inspectLog (b : Buffers) (x : Segment) := headLog b ++ gapLog b x

theorem inspectScope (e : Loaded l a) (span : BlockSpan a.b x) :
    Scoped os.profile a.b (inspectLog a.b x) := (headScope e).append (gapScope e span)

theorem inspectFront (e : Loaded l a) (act : Active a s receivePC)
    (src : Front a.b m state) (queue : state.queue = x :: xs)
    (bank : Installed os.profile a.b m (bytes s.mem) slots) :
    ∃ t, Path engine os.profile a.b (inspectLog a.b x) s t ∧
      Active a t (if x.offset = state.credit.stream.consumed.toNat then roomStart .data else finalPC) ∧
      Installed os.profile a.b m (bytes t.mem) slots ∧
      HeadReg t (BitVec.ofNat 64 x.block) ∧ BlockReg t (blockPtr a.b x) := by
  have g := e.geometry
  have hx : x ∈ state.queue := by rw [queue];exact List.mem_cons_self
  have span := src.span x hx
  have head := src.headWord g bank
  rw [queue] at head
  change wordAt _ _ = BitVec.ofNat 64 x.block at head
  obtain ⟨u,first,eq,ready,ptr⟩ := loadHead e act head
  rw [headPC,if_neg (span.nonzero g)] at ready
  have atU : Installed os.profile a.b m (bytes u.mem) slots := by rw [eq];exact bank
  obtain ⟨t,next,same,after,rel,abs⟩ := checkGap e ready ptr span
    (src.offsetWord g atU hx) (src.cursorWord g atU)
  simp only [gapPC,src.offsetEq hx] at after
  exact ⟨t,first.append next,after,by rw [same];exact atU,rel,abs⟩

theorem dataSpace (e : Loaded l a) (z : RoomImage a) (rest : Children Arm64.State)
    (act : Active a s receivePC)
    (src : Front a.b m state) (queue : state.queue = x :: xs)
    (contiguous : x.offset = state.credit.stream.consumed.toNat)
    (source : RoomSource a.b m q state)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (saved : (reserveSlot os.profile,BitVec.ofNat 64 q.reserve) ∈ slots)
    (fresh : ∀ d ∈ slots.map Prod.fst, sharedOffset os.profile+8 ≤ d ∨ d+8 ≤ sharedOffset os.profile) :
    ∃ log t, Route engine os.profile a.b (roomChildren a rest)
      ((inspectLog a.b x).map Observation.step ++ decisionLog a .data rest log) s t ∧
      Active a t (checkedPC .data (room q state)) ∧
      Installed os.profile a.b m (bytes t.mem) slots ∧
      reg t 0 = (BitVec.ofNat 64 (room q state)) ∧
      HeadReg t (BitVec.ofNat 64 x.block) ∧ BlockReg t (blockPtr a.b x) ∧
      CheckedRoom a .data log := by
  obtain ⟨u,path,ready,atU,rel,abs⟩ := inspectFront e act src queue bank
  rw [if_pos contiguous] at ready
  obtain ⟨log,t,calls,after,atT,value,k1,k2,seen⟩ :=
    checkRoom e z rest ready source atU saved fresh
  have span := src.span x (by rw [queue];exact List.mem_cons_self)
  exact ⟨log,t,(Route.block path (inspectScope e span)).append calls,after,atT,value,
    k1.trans rel,k2.trans abs,seen⟩

end Quic.StreamTell.ARM64
