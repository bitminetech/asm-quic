import Proofs.QuicStreamTellRISCV64Gap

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

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

theorem emptyFront (e : Loaded l a) (act : Active l a s receivePC)
    (src : Front a.b m state) (empty : state.queue = [])
    (bank : Installed .linuxRV a.b m (bytes a s) slots) :
    ∃ t, Path engine .linuxRV a.b (headLog a.b) s t ∧
      Active l a t finalPC ∧ Installed .linuxRV a.b m (bytes a t) slots := by
  have head := src.headWord e.geometry bank
  rw [empty] at head
  obtain ⟨t,path,same,ready,_⟩ := loadHead e act head
  exact ⟨t,path,ready,by rw [same];exact bank⟩

def inspectLog (b : Buffers) (x : Segment) := headLog b ++ gapLog b x

theorem inspectScope (e : Loaded l a) (span : BlockSpan a.b x) :
    Scoped .linuxRV a.b (inspectLog a.b x) := (headScope e).append (gapScope e span)

theorem inspectFront (e : Loaded l a) (act : Active l a s receivePC)
    (src : Front a.b m state) (queue : state.queue = x :: xs)
    (bank : Installed .linuxRV a.b m (bytes a s) slots) :
    ∃ t, Path engine .linuxRV a.b (inspectLog a.b x) s t ∧
      Active l a t (if x.offset = state.credit.stream.consumed.toNat then roomStart .data else finalPC) ∧
      Installed .linuxRV a.b m (bytes a t) slots ∧
      HeadReg t (BitVec.ofNat 64 x.block) ∧ BlockReg t (blockPtr a.b x) := by
  have g := e.geometry
  have hx : x ∈ state.queue := by rw [queue];exact List.mem_cons_self
  have span := src.span x hx
  have head := src.headWord g bank
  rw [queue] at head
  change wordAt _ _ = BitVec.ofNat 64 x.block at head
  obtain ⟨u,first,eq,ready,ptr⟩ := loadHead e act head
  rw [headPC,if_neg (span.nonzero g)] at ready
  have atU : Installed .linuxRV a.b m (bytes a u) slots := by rw [eq];exact bank
  obtain ⟨t,next,same,after,rel,abs⟩ := checkGap e ready ptr span
    (src.offsetWord g atU hx) (src.cursorWord g atU)
  simp only [gapPC,src.offsetEq hx] at after
  exact ⟨t,first.append next,after,by rw [same];exact atU,rel,abs⟩

theorem dataSpace (e : Loaded l a) (z : RoomImage a) (rest : Children RAMMachine)
    (act : Active l a s receivePC)
    (src : Front a.b m state) (queue : state.queue = x :: xs)
    (contiguous : x.offset = state.credit.stream.consumed.toNat)
    (source : RoomSource a.b m q state)
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (saved : (reserveSlot .linuxRV,BitVec.ofNat 64 q.reserve) ∈ slots)
    (fresh : ∀ d ∈ slots.map Prod.fst, sharedOffset .linuxRV+8 ≤ d ∨ d+8 ≤ sharedOffset .linuxRV) :
    ∃ log t, Route engine .linuxRV a.b (roomChildren a rest)
      ((inspectLog a.b x).map Observation.step ++ decisionLog a .data rest log) s t ∧
      Active l a t (checkedPC .data (room q state)) ∧
      Installed .linuxRV a.b m (bytes a t) slots ∧
      HasWord t 10 (BitVec.ofNat 64 (room q state)) ∧
      HeadReg t (BitVec.ofNat 64 x.block) ∧ BlockReg t (blockPtr a.b x) ∧
      CheckedRoom a .data log := by
  obtain ⟨u,path,ready,atU,rel,abs⟩ := inspectFront e act src queue bank
  rw [if_pos contiguous] at ready
  obtain ⟨log,t,calls,after,atT,value,k1,k2,seen⟩ :=
    checkRoom e z rest ready source atU saved fresh
  have span := src.span x (by rw [queue];exact List.mem_cons_self)
  exact ⟨log,t,(Route.block path (inspectScope e span)).append calls,after,atT,value,
    k1 _ rel,k2 _ abs,seen⟩

end Quic.StreamTell.RISCV64
