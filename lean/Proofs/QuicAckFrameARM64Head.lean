import Proofs.QuicAckFrameARM64Counter

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

structure Ready (a : Invocation os) (k : Fin 6) (v : Varint) (off : Nat) (s : State) : Prop where
  position : At a s (putBegin k)
  value : reg s 1 = number v
  dst : reg s 0 = dest a.b off

def tagLog (b : Buffers) (x : Input) : List Event :=
  [⟨b.entry + 92,4,[(.write,dest b x.start,1)]⟩,
   ⟨b.entry + 96,4,[(.read,rangeAt b 0 + 8,8)]⟩]

theorem tag (e : Loaded l a) (h : Inputs a.b (original a) x) (ok : 40 ≤ room x)
    (p23 : At a s 92) (q : ToTag a x s) :
    ∃ t, Runs a (tagLog a.b x) s t ∧ Ready a 0 x.first.high (x.start+1) t ∧
      Cursor a t 0 (selected x).length ∧ packet a.b (original a) (bytes t.mem) x.start [2] := by
  have g := e.geometry
  have fit := startFits ok
  have hit := g.packetByte fit
  have output : a.b.arena.Contains (reg s 0) := q.address.symm ▸ hit
  let u24 := op3800140a s
  have r23 := site23 e p23 (Framed.write e p23.frame _ _ (.inr (.inl ⟨output.1,output.2⟩)))
  have store : ByteWrite (bytes s.mem) (bytes u24.mem) (dest a.b x.start) 2 := by
    rw [← q.address]
    change ByteWrite _ (bytes (s.mem.write8 (reg s 0) ((reg s 10).setWidth 8))) _ _
    rw [q.tag]
    exact byteWrite s.mem (reg s 0) (2#8)
  have frame : Framed a u24 := Framed.extend p23.frame (byteFrame _ output _)
  have p24 : At a u24 96 := by
    refine ⟨?_,p23.live,frame⟩
    change s.pc + 4 = _
    rw [p23.pc,BitVec.add_assoc];rfl
  have kept := (store.stack g fit).keeps g
  have saved := Saved.keep e q.cursor.saved kept
  have w := highWord g h (s := bytes u24.mem) (fun y hy => frame.outside y hy)

  have read : u24.mem.canRead (reg u24 21+8) 8 = true := by
    have slot : reg u24 21 = rangeAt a.b 0 := q.cursor.slot
    rw [slot]
    exact Framed.read e frame _ _ w.scope
  let u25 := opf94006a1 u24
  have r24 := site24 e p24 read
  have p25 : At a u25 100 := by
    refine ⟨?_,p24.live,p24.frame⟩
    change u24.pc + BitVec.ofNat 64 4 = _
    rw [p24.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have run := r23.append (r24)
  refine ⟨u25,?_,⟨p25,?_,?_⟩,⟨⟨saved,q.cursor.sp,q.cursor.state,q.cursor.request,q.cursor.answer,q.cursor.vector,?_⟩,q.cursor.slot,q.cursor.left⟩,
    tagPacket g ok q.view store⟩

  · have slot : reg u24 21 = rangeAt a.b 0 := q.cursor.slot
    simp only [observe,q.address,slot] at run
    exact run
  · change u24.mem.read64 (reg s 21 + 8) = _
    rw [q.cursor.slot,read_word _ _ w.fit,w.value]
  · change reg s 0 + 1 = _
    rw [q.address];exact dest_add _ _ 1
  · intro j hj
    refine Eq.trans ?_ (q.cursor.fixed j hj)
    change ((s.regs.write 0 _).write 1 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 0 by rcases hj with rfl|q <;> bv_omega),
      if_neg (show j ≠ 1 by rcases hj with rfl|q <;> bv_omega)]

theorem tagScope (e : Loaded l a) (h : Inputs a.b (original a) x) (ok : 40 ≤ room x) :
    Scoped os.profile a.b (tagLog a.b x) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  have hit := g.packetByte (startFits ok)
  unfold tagLog
  refine Scoped.cons (g.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl ⟨hit.1,hit.2⟩)))) ?_
  refine Scoped.cons (g.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) (singleAccess ((highWord g h (s := original a) (fun _ _ => rfl)).scope))) ?_
  exact Scoped.empty

end Quic.AckFrame.ARM64
