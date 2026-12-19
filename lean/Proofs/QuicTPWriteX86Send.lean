import Proofs.QuicTPWriteX86Sites

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)
variable {dst : Address}

def sendLog (p : Profile) (b : Buffers) (k : Fin 6) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (putBegin k + 0),5,[(.write,field p b 24,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 5),5,[(.write,field p b 0,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 10),5,[(.write,field p b 8,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 15),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 20),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 25),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 30),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 35),5,[(.write,b.childSP p,8)]⟩]

structure Sent {os : OS} (a : Invocation os) (k : Fin 6) (key v : Varint) (dst : Address) (s t : Cpu) : Prop where
  ready : Prepared a k key v t
  memory : Deposited os.profile a.b (bytes s.mem) (bytes t.mem) key v dst

  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  kept : ∀ j, Quic.HeapFree.X86_64.preserved j → t.regs.get j = s.regs.get j

private theorem childCanonical (b : Address) (lo : canonical (b - 0x52e0) = true)
    (hi : canonical (b + 39) = true) : canonical b = true := by
  simp only [canonical,Bool.or_eq_true,beq_iff_eq,← BitVec.toNat_inj,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    show (131071 : Address).toNat = 131071 by rfl,show (0 : Address).toNat = 0 by rfl,
    show (39 : Address).toNat = 39 by rfl,show (21216 : Address).toNat = 21216 by rfl,
    BitVec.toNat_sub,BitVec.toNat_add] at *
  omega

theorem send (e : Loaded l a) (z : Environment a) (p : At a s (putBegin k))
    (sp : s.regs.rsp = a.b.fp os.profile)
    (id : s.regs.rsi = BitVec.ofNat 64 key.val) (val : s.regs.rdx = BitVec.ofNat 64 v.val)
    (dest : s.regs.rdi = dst) (df : s.flags.df = false)
    (room : wordAt (bytes s.mem) (field os.profile a.b 16) = 17) :
    ∃ t, Runs a (sendLog os.profile a.b k) s t ∧ Sent a k key v dst s t := by
  have g := e.geometry
  have stackSize : os.profile.stack = 8 := by cases os <;> rfl
  have work : a.b.work os.profile = s.regs.rsp + 32 := by
    rw [sp];cases os <;> rfl
  have arg : field os.profile a.b 0 = s.regs.rsp + 32 := by
    rw [field,work,BitVec.add_assoc];rfl
  have cell0 := g.slot (i := 0) (by decide) (by decide)
  have value : field os.profile a.b 8 = s.regs.rsp + 40 := by
    rw [field,work,BitVec.add_assoc];rfl
  have cell8 := g.slot (i := 8) (by decide) (by decide)
  have cap : field os.profile a.b 16 = s.regs.rsp + 48 := by
    rw [field,work,BitVec.add_assoc];rfl
  have cell16 := g.slot (i := 16) (by decide) (by decide)
  have cur : field os.profile a.b 24 = s.regs.rsp + 56 := by
    rw [field,work,BitVec.add_assoc];rfl
  have cell24 := g.slot (i := 24) (by decide) (by decide)
  have out : field os.profile a.b 32 = s.regs.rsp + 64 := by
    rw [field,work,BitVec.add_assoc];rfl
  have child : a.b.childSP os.profile = s.regs.rsp - 8 := by
    rw [Buffers.childSP,stackSize,← sp];rfl

  have canon : canonical (a.b.child .integer) = true := by
    exact childCanonical _ z.widthCanonical z.widthReturn
  let u1 := op48897c2438 s
  have r0 := putAt0 (k := k) e p
  obtain ⟨f0,m0⟩ := store_at e p.frame (t := u1) (w := dst)
    (.inr cell24.write) (by rw [cur, ← dest];rfl)
  have p1 : At a u1 (putBegin k + 5) := by
    refine ⟨?_,p.live,f0⟩
    change s.rip + BitVec.ofNat 64 5 = _
    rw [p.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u2 := op4889742420 u1
  have r1 := putAt5 (k := k) e p1
  obtain ⟨f1,m1⟩ := store_at e p1.frame (t := u2) (w := BitVec.ofNat 64 key.val)
    (.inr cell0.write) (by rw [arg, ← id];rfl)
  have p2 : At a u2 (putBegin k + 10) := by
    refine ⟨?_,p.live,f1⟩
    change u1.rip + BitVec.ofNat 64 5 = _
    rw [p1.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u3 := op4889542428 u2
  have r2 := putAt10 (k := k) e p2
  obtain ⟨f2,m2⟩ := store_at e p2.frame (t := u3) (w := BitVec.ofNat 64 v.val)
    (.inr cell8.write) (by rw [value, ← val];rfl)
  have p3 : At a u3 (putBegin k + 15) := by
    refine ⟨?_,p.live,f2⟩
    change u2.rip + BitVec.ofNat 64 5 = _
    rw [p2.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u4 := op488d7c2420 u3
  have r3 := putAt15 (k := k) e p3
  have p4 : At a u4 (putBegin k + 20) := by
    refine ⟨?_,p.live,p3.frame⟩
    change u3.rip + BitVec.ofNat 64 5 = _
    rw [p3.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u5 := op488d742428 u4
  have r4 := putAt20 (k := k) e p4
  have p5 : At a u5 (putBegin k + 25) := by
    refine ⟨?_,p.live,p4.frame⟩
    change u4.rip + BitVec.ofNat 64 5 = _
    rw [p4.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u6 := op488d542430 u5
  have r5 := putAt25 (k := k) e p5
  have p6 : At a u6 (putBegin k + 30) := by
    refine ⟨?_,p.live,p5.frame⟩
    change u5.rip + BitVec.ofNat 64 5 = _
    rw [p5.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u7 := op488d4c2440 u6
  have r6 := putAt30 (k := k) e p6
  have p7 : At a u7 (putBegin k + 35) := by
    refine ⟨?_,p.live,p6.frame⟩
    change u6.rip + BitVec.ofNat 64 5 = _
    rw [p6.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let t := callWriter k u7
  have jump : u7.rip+5 + displacement k = a.b.child .integer := by
    rw [p7.pc];exact toPut e k
  have resume : u7.rip+5 = continuation (a.calls k) := by
    rw [p7.pc,fromPut e k,BitVec.add_assoc,show (5 : Address) = BitVec.ofNat 64 5 by rfl,← BitVec.ofNat_add]
  have r7 := putAt35 (k := k) e p7 (by rw [jump];exact canon)
  obtain ⟨f7,m7⟩ := store_at e p7.frame (t := t) (w := continuation (a.calls k))
    (.inr (g.x86Return stackSize).1.write) (by rw [child, ← resume];rfl)
  change bytes t.mem = written (bytes u3.mem) (a.b.childSP os.profile) (continuation (a.calls k)) at m7
  have path := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7)))))))
  have data : Deposited os.profile a.b (bytes s.mem) (bytes t.mem) key v dst := by
    rw [m7,m2,m1,m0]
    exact (g.deposited _ _ _ _ room).link g stackSize _
  refine ⟨t,?_,⟨f7,jump,p.live,child.symm,arg.symm,value.symm,cap.symm,out.symm,?_,?_,?_,df,?_⟩,
    data,rfl,?_⟩
  · simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p.pc,p1.pc,p2.pc,p3.pc,p4.pc,p5.pc,p6.pc,p7.pc] at path
    simp only [sendLog,arg,value,cur,child]
    exact path
  · rw [read_word _ _ cell0.fit,data.idWord]
  · rw [read_word _ _ cell8.fit,data.valueWord]
  · rw [read_word _ _ cell16.fit,data.available]
  · change t.mem.readSize .q (s.regs.rsp-8) = _
    rw [← child,read_word _ _ (g.x86Return stackSize).1.fit,m7,Quic.StreamFree.Registered.wordWritten]
  · intro j hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.TPWrite.X86_64
