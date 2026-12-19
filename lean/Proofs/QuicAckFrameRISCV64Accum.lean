import Proofs.QuicAckFrameRISCV64Head

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.Put24.Contract (Profile)
variable {bs : List UInt8}

structure Accum (a : Invocation) (x : Input) (i n : Nat) (bs : List UInt8) (s : RAMMachine) : Prop where
  cursor : Cursor a s i n
  pkt : packet a.b (original a) (bytes a s) x.start bs
  next : HasWord s 10 (dest a.b (x.start + bs.length))

theorem advance (e : Loaded l a) (z : Environment a) (c : Cursor a s i n)
    (pkt : packet a.b (original a) (bytes a s) x.start bs)
    (r : Ready l a k v (x.start+bs.length) s)
    (fit : x.start + (bs ++ Varint.encodeList v).length ≤ 1184) :
    ∃ t, Route engine .linuxRV a.b (children a z) (emitLog a.b k v (x.start+bs.length)) s t ∧
      At (a := a) l t (putBegin k + 72) ∧ Accum a x i n (bs ++ Varint.encodeList v) t ∧
      Emitted l a k v (x.start+bs.length) s t := by
  rw [List.length_append,← Nat.add_assoc] at fit
  obtain ⟨t,path,h⟩ := emit e z r.position c.sp r.value r.dst fit
  refine ⟨t,path,h.position,⟨c.advance e h,pkt.append h.packet,?_⟩,h⟩
  rw [List.length_append,← Nat.add_assoc]
  exact h.next

def prepareLog (b : Buffers) (x : Input) :=
  countLog b ++ limitLog b x ++ counterLog b ++ tagLog b x

theorem prepare (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p : At (a := a) l s (afterTest x)) (q : Tested a x s) (ok : 40 ≤ room x) :
    ∃ t, Runs a (prepareLog a.b x) s t ∧ Ready l a 0 x.first.high (x.start+1) t ∧
      Cursor a t 0 (selected x).length ∧ packet a.b (original a) (bytes a t) x.start [2] := by
  rw [afterTest,if_neg (Nat.not_lt.mpr ok)] at p
  obtain ⟨u,r,pu,m⟩ := count e h q p ok
  obtain ⟨w,d,pw,c⟩ := limit e h pu m
  obtain ⟨y,f,py,b⟩ := toTag e pw c
  obtain ⟨t,g,pt,cur,pkt⟩ := tag e h ok py b
  exact ⟨t,((r.append d).append f).append g,pt,cur,pkt⟩

theorem prepareScope (e : Loaded l a) (h : Inputs a.b (original a) x) (ok : 40 ≤ room x) :
    Scoped .linuxRV a.b (prepareLog a.b x) :=
  (((countScope e h).append (limitScope e x)).append (counterScope e)).append (tagScope e h ok)

noncomputable def firstLog (b : Buffers) (x : Input) : List (Observation CallLog) :=
  (prepareLog b x).map Observation.step ++ emitLog b 0 x.first.high (x.start+1)

theorem firstField (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At (a := a) l s (afterTest x)) (q : Tested a x s) (ok : 40 ≤ room x) :
    ∃ t, Route engine .linuxRV a.b (children a z) (firstLog a.b x) s t ∧
      At (a := a) l t 158 ∧
      Accum a x 0 (selected x).length ([2] ++ Varint.encodeList x.first.high) t := by
  obtain ⟨u,r,b,c,pkt⟩ := prepare e h p q ok
  have fit : x.start + ([2] ++ Varint.encodeList x.first.high).length ≤ 1184 := by
    rw [List.length_append,List.length_cons,List.length_nil]
    have := length_le x.first.high
    unfold room at ok
    omega
  obtain ⟨t,d,pos,acc,_⟩ := advance e z c pkt b fit
  exact ⟨t,Route.append (Route.block r.path (prepareScope e h ok)) d,pos,acc⟩

end Quic.AckFrame.RISCV64
