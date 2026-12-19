import Proofs.QuicAckFrameX86Time

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.Put24.Contract (Profile)
variable {bs : List UInt8} {r : Interval}

theorem Cursor.counter (e : Loaded l a) (c : Cursor a s i n) :
    s.mem.readSize .q (s.regs.rsp+8) = BitVec.ofNat 64 n := by
  rw [c.sp,read_word _ _ (counterCell e).fit,c.left]
def amountLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + 264,3,[]⟩,
   ⟨b.entry + 267,5,[(.read,b.fp p + 8,8)]⟩]

theorem amountStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p70 : At a s 264) (q : Accum a x 0 (selected x).length bs s) :
    ∃ t, Runs a (amountLog os.profile a.b) s t ∧ Ready a 2 (countField h.valid) (x.start+bs.length) t ∧
      Accum a x 0 (selected x).length bs t := by
  let u71 := op4889c7 s
  have r70 := site70 e p70
  have p71 : At a u71 267 := by
    refine ⟨?_,p70.live,p70.frame⟩
    change s.rip + BitVec.ofNat 64 3 = _
    rw [p70.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u72 := op488b742408 u71
  have r71 := site71 e p71
  have p72 : At a u72 272 := by
    refine ⟨?_,p71.live,p71.frame⟩
    change u71.rip + BitVec.ofNat 64 5 = _
    rw [p71.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have path := r70.append r71
  have stack : u71.regs.rsp = a.b.fp os.profile := q.cursor.sp
  simp [observe,Ea.addr,Ea.offset,Regs.get,p70.pc,p71.pc,stack] at path
  refine ⟨u72,path,⟨p72,?_,q.next⟩,q.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  change s.mem.readSize .q (s.regs.rsp+8) = _
  rw [countNumber];exact Cursor.counter e q.cursor

theorem amountScope (e : Loaded l a) : Scoped os.profile a.b (amountLog os.profile a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  unfold amountLog
  refine Scoped.cons (g.observed (d := 264) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 267) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (counterCell e).read))))) ?_
  exact Scoped.empty

noncomputable def amountFieldLog (p : Profile) (b : Buffers) {x : Input} (hv : Valid x) (off : Nat) :
    List (Observation CallLog) :=
  (amountLog p b).map Observation.step ++ emitLog p b 2 (countField hv) off

theorem amountField (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At a s 264) (q : Accum a x 0 (selected x).length bs s)
    (fit : x.start + (bs ++ Varint.encodeList (countField h.valid)).length ≤ 1184) :
    ∃ t, Route engine os.profile a.b (children a) (amountFieldLog os.profile a.b h.valid (x.start+bs.length)) s t ∧
      At a t 340 ∧ Accum a x 0 (selected x).length (bs ++ Varint.encodeList (countField h.valid)) t := by
  obtain ⟨u,r,b,c⟩ := amountStep e h p q
  obtain ⟨t,d,pos,acc,_⟩ := advance e z c.cursor c.pkt b fit
  exact ⟨t,Route.append (Route.block r (amountScope e)) d,pos,acc⟩

end Quic.AckFrame.X86_64
