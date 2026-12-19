import Proofs.QuicAckFrameX86Head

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
variable {bs : List UInt8}

structure Accum (a : Invocation os) (x : Input) (i n : Nat) (bs : List UInt8) (s : Cpu) : Prop where
  cursor : Cursor a s i n
  pkt : packet a.b (original a) (bytes s.mem) x.start bs
  next : s.regs.rax = (dest a.b (x.start + bs.length))

theorem advance (e : Loaded l a) (z : Environment a) (c : Cursor a s i n)
    (pkt : packet a.b (original a) (bytes s.mem) x.start bs)
    (r : Ready a k v (x.start+bs.length) s)
    (fit : x.start + (bs ++ Varint.encodeList v).length ≤ 1184) :
    ∃ t, Route engine os.profile a.b (children a) (emitLog os.profile a.b k v (x.start+bs.length)) s t ∧
      At a t (putBegin k + 68) ∧ Accum a x i n (bs ++ Varint.encodeList v) t ∧
      Emitted a k v (x.start+bs.length) s t := by
  rw [List.length_append,← Nat.add_assoc] at fit
  have df : s.flags.df = false := (congrArg Prod.fst c.ambient).trans e.direction
  obtain ⟨t,path,h⟩ := emit e z r.position c.sp r.value r.dst df fit
  refine ⟨t,path,h.position,⟨c.advance e h,pkt.append h.packet,?_⟩,h⟩
  rw [List.length_append,← Nat.add_assoc]
  exact h.next

def prepareLog (p : Profile) (b : Buffers) (x : Input) :=
  countLog b ++ limitLog b x ++ counterLog p b ++ tagLog b x

theorem prepare (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p : At a s (afterTest x)) (q : Tested a x s) (ok : 40 ≤ room x) :
    ∃ t, Runs a (prepareLog os.profile a.b x) s t ∧ Ready a 0 x.first.high (x.start+1) t ∧
      Cursor a t 0 (selected x).length ∧ packet a.b (original a) (bytes t.mem) x.start [2] := by
  rw [afterTest,if_neg (Nat.not_lt.mpr ok)] at p
  obtain ⟨u,r,pu,m⟩ := count e h q p ok
  obtain ⟨w,d,pw,c⟩ := limit e h pu m
  obtain ⟨y,f,py,b⟩ := toTag e pw c
  obtain ⟨t,g,pt,cur,pkt⟩ := tag e h ok py b
  exact ⟨t,((r.append d).append f).append g,pt,cur,pkt⟩

theorem prepareScope (e : Loaded l a) (h : Inputs a.b (original a) x) (ok : 40 ≤ room x) :
    Scoped os.profile a.b (prepareLog os.profile a.b x) :=
  (((countScope e h).append (limitScope e x)).append (counterScope e)).append (tagScope e h ok)

noncomputable def firstLog (p : Profile) (b : Buffers) (x : Input) : List (Observation CallLog) :=
  (prepareLog p b x).map Observation.step ++ emitLog p b 0 x.first.high (x.start+1)

theorem firstField (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At a s (afterTest x)) (q : Tested a x s) (ok : 40 ≤ room x) :
    ∃ t, Route engine os.profile a.b (children a) (firstLog os.profile a.b x) s t ∧
      At a t 154 ∧
      Accum a x 0 (selected x).length ([2] ++ Varint.encodeList x.first.high) t := by
  obtain ⟨u,r,b,c,pkt⟩ := prepare e h p q ok
  have fit : x.start + ([2] ++ Varint.encodeList x.first.high).length ≤ 1184 := by
    rw [List.length_append,List.length_cons,List.length_nil]
    have := length_le x.first.high
    unfold room at ok
    omega
  obtain ⟨t,d,pos,acc,_⟩ := advance e z c pkt b fit
  exact ⟨t,Route.append (Route.block r (prepareScope e h ok)) d,pos,acc⟩

end Quic.AckFrame.X86_64
