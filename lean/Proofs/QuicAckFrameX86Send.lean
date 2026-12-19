import Proofs.QuicAckFrameX86Sites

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


open Quic.Put24.Contract (Profile)
variable {dst : Address}
def sendLog (p : Profile) (b : Buffers) (k : Fin 6) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (putBegin k + 0),5,[(.write,b.work p,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 5),9,[(.write,b.cap p,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 14),5,[(.write,b.cursor p,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 19),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 24),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 29),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 34),5,[(.write,b.childSP p,8)]⟩]


structure Sent {os : OS} (a : Invocation os) (k : Fin 6) (v : Varint) (dst : Address) (s t : Cpu) : Prop where
  ready : Prepared a k v t
  memory : Deposited os.profile a.b (bytes s.mem) (bytes t.mem) v dst

  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  kept : ∀ j, Quic.HeapFree.X86_64.preserved j → t.regs.get j = s.regs.get j

theorem send (e : Loaded l a) (z : Environment a) (p : At a s (putBegin k))
    (sp : s.regs.rsp = a.b.fp os.profile) (val : s.regs.rsi = number v) (dest : s.regs.rdi = dst) :
    ∃ t, Runs a (sendLog os.profile a.b k) s t ∧ Sent a k v dst s t := by
  have g := e.geometry
  have stackSize : os.profile.stack = 8 := by cases os <;> rfl
  have eq : a.b.work os.profile = s.regs.rsp + 16 := by
    rw [sp];cases os <;> rfl
  have cap : a.b.cap os.profile = s.regs.rsp + 24 := by
    rw [Buffers.cap,eq,BitVec.add_assoc];rfl

  have out : a.b.out os.profile = s.regs.rsp + 32 := by
    rw [Buffers.out,eq,BitVec.add_assoc];rfl
  have cur : a.b.cursor os.profile = s.regs.rsp + 48 := by
    rw [Buffers.cursor,eq,BitVec.add_assoc];rfl

  have child : a.b.childSP os.profile = s.regs.rsp - 8 := by
    rw [Buffers.childSP,stackSize,← sp];rfl
  have canon : canonical (a.b.child .put) = true := by
    apply (z.executable _ _).2
    simp [Region.Contains,putCode,Vput.X86_64.bytes]
  let u1 := op4889742410 s
  have r0 := putAt0 (k := k) e p
  obtain ⟨f0,m0⟩ := store_at e p.frame (t := u1) (w := number v)
    (.inr g.valueCell.write) (by rw [eq, ← val];rfl)
  have p1 : At a u1 (putBegin k + 5) := by
    refine ⟨?_,p.live,f0⟩
    change s.rip + BitVec.ofNat 64 5 = _
    rw [p.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u2 := op48c744241808000000 u1
  have r1 := putAt5 (k := k) e p1
  obtain ⟨f1,m1⟩ := store_at e p1.frame (t := u2) (w := 8)
    (.inr g.capCell.write) (by rw [cap];rfl)
  have p2 : At a u2 (putBegin k + 14) := by
    refine ⟨?_,p.live,f1⟩
    change u1.rip + BitVec.ofNat 64 9 = _
    rw [p1.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u3 := op48897c2430 u2
  have r2 := putAt14 (k := k) e p2
  obtain ⟨f2,m2⟩ := store_at e p2.frame (t := u3) (w := dst)
    (.inr g.cursorCell.write) (by rw [cur, ← dest];rfl)
  have p3 : At a u3 (putBegin k + 19) := by
    refine ⟨?_,p.live,f2⟩
    change u2.rip + BitVec.ofNat 64 5 = _
    rw [p2.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u4 := op488d7c2410 u3
  have r3 := putAt19 (k := k) e p3
  have p4 : At a u4 (putBegin k + 24) := by
    refine ⟨?_,p.live,p3.frame⟩
    change u3.rip + BitVec.ofNat 64 5 = _
    rw [p3.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u5 := op488d742418 u4
  have r4 := putAt24 (k := k) e p4
  have p5 : At a u5 (putBegin k + 29) := by
    refine ⟨?_,p.live,p4.frame⟩
    change u4.rip + BitVec.ofNat 64 5 = _
    rw [p4.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u6 := op488d542420 u5
  have r5 := putAt29 (k := k) e p5
  have p6 : At a u6 (putBegin k + 34) := by
    refine ⟨?_,p.live,p5.frame⟩
    change u5.rip + BitVec.ofNat 64 5 = _
    rw [p5.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u7 := callWriter k u6
  have jump : u6.rip+5 + displacement k = a.b.child .put := by
    rw [p6.pc];exact toPut e k
  have resume : u6.rip+5 = continuation (a.calls k) := by
    rw [p6.pc,fromPut e k,BitVec.add_assoc,show (5 : Address) = BitVec.ofNat 64 5 by rfl,← BitVec.ofNat_add]
  have r6 := putAt34 (k := k) e p6 (by rw [jump];exact canon)
  obtain ⟨f6,m6⟩ := store_at e p6.frame (t := u7) (w := continuation (a.calls k))
    (.inr (g.x86Return stackSize).1.write) (by rw [child, ← resume];rfl)
  change bytes u7.mem = written (bytes u3.mem) (a.b.childSP os.profile) (continuation (a.calls k)) at m6
  have path := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6))))))
  have data : Deposited os.profile a.b (bytes s.mem) (bytes u7.mem) v dst := by
    rw [m6,m2,m1,m0]
    exact (g.deposited _ _ _).link g stackSize _
  refine ⟨u7,?_,⟨f6,data.staged,jump,p.live,child.symm,eq.symm,cap.symm,out.symm,?_⟩,
    data,rfl,?_⟩
  · simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p.pc,p1.pc,p2.pc,p3.pc,p4.pc,p5.pc,p6.pc] at path
    simp only [sendLog,eq,cap,cur,child]
    exact path
  · change u7.mem.readSize .q (s.regs.rsp-8) = _
    rw [← child,read_word _ _ (g.x86Return stackSize).1.fit,m6,Quic.StreamFree.Registered.wordWritten]
  · intro j hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.AckFrame.X86_64
