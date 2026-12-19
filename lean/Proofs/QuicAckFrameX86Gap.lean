import Proofs.QuicAckFrameX86Back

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

variable {prev : Interval} {rs : List Interval}

def Cached (_s : Cpu) (_r : Interval) : Prop :=
  True

theorem Cached.keep {off : Nat} (c : Cached s r) (_h : Emitted a k v off s t) :
    Cached t r :=
  c

def gapLog (b : Buffers) (i : Nat) : List Event :=
  [⟨b.entry + 430,3,[(.read,rangeAt b i,8)]⟩,
   ⟨b.entry + 433,4,[]⟩,
   ⟨b.entry + 437,4,[(.read,rangeAt b (i+1) + 8,8)]⟩,
   ⟨b.entry + 441,4,[]⟩,
   ⟨b.entry + 445,3,[]⟩]

theorem gapStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p109 : At a s 430) (q : Accum a x i n bs s)
    (rem : Remaining x i prev (r::rs)) :
    ∃ t, Runs a (gapLog a.b i) s t ∧ Ready a 4 (gap prev.low r) (x.start+bs.length) t ∧
      Accum a x (i+1) n bs t ∧ Cached t r := by
  have stable : Stable os.profile a.b (bytes s.mem) (original a) := fun y hy => p109.frame.outside y hy
  have g := e.geometry
  have old := (rem.here.words h g stable).1
  obtain ⟨low,high⟩ := rem.next.here.words h g stable
  have height := rem.order.1
  have separation := rem.order.2.1
  let u110 := op488b33 s
  have r109 := site109 e p109
  have p110 : At a u110 433 := by
    refine ⟨?_,p109.live,p109.frame⟩
    change s.rip + BitVec.ofNat 64 3 = _
    rw [p109.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u111 := op4883c310 u110
  have r110 := site110 e p110
  have p111 : At a u111 437 := by
    refine ⟨?_,p110.live,p110.frame⟩
    change u110.rip + BitVec.ofNat 64 4 = _
    rw [p110.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u112 := op482b7308 u111
  have r111 := site111 e p111
  have p112 : At a u112 441 := by
    refine ⟨?_,p111.live,p111.frame⟩
    change u111.rip + BitVec.ofNat 64 4 = _
    rw [p111.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u113 := op4883ee02 u112
  have r112 := site112 e p112
  have p113 : At a u113 445 := by
    refine ⟨?_,p112.live,p112.frame⟩
    change u112.rip + BitVec.ofNat 64 4 = _
    rw [p112.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u114 := op4889c7 u113
  have r113 := site113 e p113
  have p114 : At a u114 448 := by
    refine ⟨?_,p113.live,p113.frame⟩
    change u113.rip + BitVec.ofNat 64 3 = _
    rw [p113.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have run := r109.append (r110.append (r111.append (r112.append (r113))))
  have slot : u111.regs.rbx = rangeAt a.b (i+1) := by
    change s.regs.rbx + 16 = _
    rw [q.cursor.slot,range_next]
  simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p109.pc,p110.pc,p111.pc,p112.pc,p113.pc,q.cursor.slot,slot] at run
  refine ⟨u114,run,⟨p114,?_,q.next⟩,⟨⟨⟨q.cursor.saved,q.cursor.sp,q.cursor.state,q.cursor.request,q.cursor.answer,q.cursor.ambient,q.cursor.r14,q.cursor.r15⟩,slot,q.cursor.left⟩,q.pkt,q.next⟩,trivial⟩
  change s.mem.readSize .q (s.regs.rbx+0) - s.mem.readSize .q (u111.regs.rbx+8) - 2 = _
  rw [q.cursor.slot,show rangeAt a.b i + 0 = rangeAt a.b i from BitVec.add_zero _,slot,
    read_word _ _ old.fit,read_word _ _ high.fit,old.value,high.value,gapNumber separation]

theorem gapScope (e : Loaded l a) (h : Inputs a.b (original a) x)
    (rem : Remaining x i prev (r::rs)) :
    Scoped os.profile a.b (gapLog a.b i) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  have old := (rem.here.words h g (s := original a) (fun _ _ => rfl)).1
  obtain ⟨low,high⟩ := rem.next.here.words h g (s := original a) (fun _ _ => rfl)
  unfold gapLog
  refine Scoped.cons (g.observed (d := 430) (w := 3) (by rw [len];decide) (by decide) (singleAccess (old.scope))) ?_
  refine Scoped.cons (g.observed (d := 433) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 437) (w := 4) (by rw [len];decide) (by decide) (singleAccess (high.scope))) ?_
  refine Scoped.cons (g.observed (d := 441) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 445) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.X86_64
