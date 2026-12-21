import Proofs.QuicStreamTellRISCV64SizeData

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

def planLog (b : Buffers) (x : Segment) (room : Nat) :=
  (limitLog b x ++ selectLog b room x.data.length) ++ sizeDataLog b

theorem planScope (e : Loaded l a) (span : BlockSpan a.b x) (room : Nat) :
    Scoped .linuxRV a.b (planLog a.b x room) :=
  ((limitScope e span).append (selectScope e room x.data.length)).append (sizeDataScope e)

theorem planLength (b : Buffers) (x : Segment) (room : Nat) :
    (planLog b x room).length ≤ 9 := by
  simp only [planLog,limitLog,selectLog,apply_ite List.length,selectCapLog,selectAllLog,sizeDataLog,
    List.length_append,List.length_cons,List.length_nil]
  split <;> decide

theorem planData (e : Loaded l a) {r : Nat}
    (act : Active l a s (checkedPC .data r)) (enough : 40 ≤ r) (small : r < 2^64)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (src : Front a.b m state) (hx : x ∈ state.queue)
    (available : HasWord s 10 (BitVec.ofNat 64 r))
    (head : HeadReg s (BitVec.ofNat 64 x.block)) (base : BlockReg s (blockPtr a.b x)) :
    let n := portion r x.data.length
    ∃ t, Path engine .linuxRV a.b (planLog a.b x r) s t ∧
      Active l a t (tagPC .data) ∧ Installed .linuxRV a.b m (bytes a t) (sizeSlots n (staged a)) ∧
      HeadReg t (BitVec.ofNat 64 x.block) ∧ BlockReg t (blockPtr a.b x) ∧ Selected t n ∧
      HasWord t 11 (BitVec.ofNat 64 (dataBytes n)) := by
  have fit : ¬ r < requiredSpace .data := Nat.not_lt.mpr enough
  rw [checkedPC,if_neg fit] at act
  have span := src.span x hx
  have sizeBound : x.data.length < 2^64 := by have := span.fits;have := e.geometry.extent;omega
  obtain ⟨u,left,first,before,h1,b1,high,len⟩ :=
    readLimit e act enough available head base span (src.sizeWord e.geometry bank hx)
  obtain ⟨v,mid,second,next,h2,b2,n⟩ :=
    selectLength e before small sizeBound h1 b1 high len
  have savedBank : Installed .linuxRV a.b m (bytes a v) (staged a) := by
    rw [second,first];exact bank
  obtain ⟨t,right,done,stored,h3,b3,amount,total⟩ := sizeData e next savedBank h2 b2 n
  exact ⟨t,(left.append mid).append right,done,stored,h3,b3,amount,total⟩

end Quic.StreamTell.RISCV64
