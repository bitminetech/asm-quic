import Proofs.QuicStreamTellX86SizeData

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

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

def planLog (p : Profile) (b : Buffers) (x : Segment) (room : Nat) :=
  (limitLog b x ++ selectLog b room x.data.length) ++ sizeDataLog p b

theorem planScope (e : Loaded l a) (span : BlockSpan a.b x) (room : Nat) :
    Scoped os.profile a.b (planLog os.profile a.b x room) :=
  ((limitScope e span).append (selectScope e room x.data.length)).append (sizeDataScope e)

theorem planLength (p : Profile) (b : Buffers) (x : Segment) (room : Nat) :
    (planLog p b x room).length ≤ 9 := by
  simp only [planLog,limitLog,selectLog,apply_ite List.length,selectCapLog,selectAllLog,sizeDataLog,
    List.length_append,List.length_cons,List.length_nil]
  split <;> decide

theorem planData (e : Loaded l a) {r : Nat}
    (act : Active a s (checkedPC .data r)) (enough : 40 ≤ r) (small : r < 2^64)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (src : Front a.b m state) (hx : x ∈ state.queue)
    (available : s.regs.rax = BitVec.ofNat 64 r)
    (head : HeadReg s (BitVec.ofNat 64 x.block)) (base : BlockReg s (blockPtr a.b x)) :
    let n := portion r x.data.length
    ∃ t, Path engine os.profile a.b (planLog os.profile a.b x r) s t ∧
      Active a t (tagPC .data) ∧ Installed os.profile a.b m (bytes t.mem) (sizeSlots n (staged a)) ∧
      HeadReg t (BitVec.ofNat 64 x.block) ∧ BlockReg t (blockPtr a.b x) ∧ Selected t n ∧
      t.regs.rsi = BitVec.ofNat 64 (dataBytes n) := by
  have fit : ¬ r < requiredSpace .data := Nat.not_lt.mpr enough
  rw [checkedPC,if_neg fit] at act
  have span := src.span x hx
  have sizeBound : x.data.length < 2^64 := by have := span.fits;have := e.geometry.extent;omega
  obtain ⟨u,left,first,before,h1,b1,high,len⟩ :=
    readLimit e act enough available head base span (src.sizeWord e.geometry bank hx)
  obtain ⟨v,mid,second,next,h2,b2,n⟩ :=
    selectLength e before small sizeBound h1 b1 high len
  have savedBank : Installed os.profile a.b m (bytes v.mem) (staged a) := by
    rw [second,first];exact bank
  obtain ⟨t,right,done,stored,h3,b3,amount,total⟩ := sizeData e next savedBank h2 b2 n
    (by cases os <;> simp [staged,initialSlots,saved] <;> decide)
  exact ⟨t,(left.append mid).append right,done,stored,h3,b3,amount,total⟩

end Quic.StreamTell.X86_64
