import Proofs.QuicAckFrameX86Counter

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

structure Ready (a : Invocation os) (k : Fin 6) (v : Varint) (off : Nat) (s : Cpu) : Prop where
  position : At a s (putBegin k)
  value : s.regs.rsi = number v
  dst : s.regs.rdi = dest a.b off

def tagLog (b : Buffers) (x : Input) : List Event :=
  [⟨b.entry + 76,3,[(.write,dest b x.start,1)]⟩,
   ⟨b.entry + 79,3,[]⟩,
   ⟨b.entry + 82,4,[(.read,rangeAt b 0 + 8,8)]⟩]

theorem tag (e : Loaded l a) (h : Inputs a.b (original a) x) (ok : 40 ≤ room x)
    (p23 : At a s 76) (q : ToTag a x s) :
    ∃ t, Runs a (tagLog a.b x) s t ∧ Ready a 0 x.first.high (x.start+1) t ∧
      Cursor a t 0 (selected x).length ∧ packet a.b (original a) (bytes t.mem) x.start [2] := by
  have g := e.geometry
  have fit := startFits ok
  have hit := g.packetByte fit
  have output : a.b.arena.Contains (s.regs.rdi) := q.address.symm ▸ hit
  let u24 := opc60702 s
  have r23 := site23 e p23
  have store : ByteWrite (bytes s.mem) (bytes u24.mem) (dest a.b x.start) 2 := by
    rw [← q.address]
    exact byteWrite s.mem s.regs.rdi (2#8)
  have frame : Framed a u24 := Framed.extend p23.frame (byteFrame _ output (2#8))
  have p24 : At a u24 79 := by
    refine ⟨?_,p23.live,frame⟩
    change s.rip + 3 = _
    rw [p23.pc,BitVec.add_assoc];rfl
  have kept := (store.stack g fit).keeps g
  have saved := Saved.keep e q.cursor.saved kept
  have w := highWord g h (s := bytes u24.mem) (fun y hy => frame.outside y hy)
  let u25 := op48ffc7 u24
  have r24 := site24 e p24
  have p25 : At a u25 82 := by
    refine ⟨?_,p24.live,p24.frame⟩
    change u24.rip + BitVec.ofNat 64 3 = _
    rw [p24.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u26 := op488b7308 u25
  have r25 := site25 e p25
  have p26 : At a u26 86 := by
    refine ⟨?_,p25.live,p25.frame⟩
    change u25.rip + BitVec.ofNat 64 4 = _
    rw [p25.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have run := r23.append (r24.append (r25))
  refine ⟨u26,?_,⟨p26,?_,?_⟩,⟨⟨saved,q.cursor.sp,q.cursor.state,q.cursor.request,q.cursor.answer,q.cursor.ambient,q.cursor.r14,q.cursor.r15⟩,q.cursor.slot,?_⟩,
    tagPacket g ok q.view store⟩

  · have slot : u25.regs.rbx = rangeAt a.b 0 := q.cursor.slot
    simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p23.pc,p24.pc,p25.pc,slot,q.address] at run
    exact run
  · change u24.mem.readSize .q (s.regs.rbx+8) = _
    rw [q.cursor.slot,read_word _ _ w.fit,w.value]
  · change s.regs.rdi + 1 = _
    rw [q.address];exact dest_add _ _ 1
  · exact (kept _ (counterSpill e)).trans q.cursor.left

theorem tagScope (e : Loaded l a) (h : Inputs a.b (original a) x) (ok : 40 ≤ room x) :
    Scoped os.profile a.b (tagLog a.b x) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  have hit := g.packetByte (startFits ok)
  unfold tagLog
  refine Scoped.cons (g.observed (d := 76) (w := 3) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl ⟨hit.1,hit.2⟩)))) ?_
  refine Scoped.cons (g.observed (d := 79) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 82) (w := 4) (by rw [len];decide) (by decide) (singleAccess ((highWord g h (s := original a) (fun _ _ => rfl)).scope))) ?_
  exact Scoped.empty

end Quic.AckFrame.X86_64
