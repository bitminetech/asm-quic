import Proofs.QuicTPWriteARM64Sites

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)
variable {dst : Address}

def sendLog (p : Profile) (b : Buffers) (k : Fin 6) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (putBegin k + 0),4,[(.write,field p b 24,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 4),4,[(.write,field p b 0,16)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 8),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 12),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 16),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 20),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 24),4,[]⟩]

structure Sent {os : OS} (a : Invocation os) (k : Fin 6) (key v : Varint) (dst : Address) (s t : State) : Prop where
  ready : Prepared a k key v t
  memory : Deposited os.profile a.b (bytes s.mem) (bytes t.mem) key v dst

  vector : t.vregs = s.vregs
  kept : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 30 → t.regs.read j = s.regs.read j

theorem send (e : Loaded l a) (p : At a s (putBegin k))
    (sp : s.sp = a.b.fp os.profile)
    (id : reg s 1 = BitVec.ofNat 64 key.val) (val : reg s 2 = BitVec.ofNat 64 v.val)
    (dest : reg s 0 = dst)
    (room : wordAt (bytes s.mem) (field os.profile a.b 16) = 17) :
    ∃ t, Runs a (sendLog os.profile a.b k) s t ∧ Sent a k key v dst s t := by
  have g := e.geometry
  have stackSize : os.profile.stack = 0 := by cases os <;> rfl
  have work : a.b.work os.profile = s.sp := by
    rw [sp];cases os <;> simp [Buffers.work,HeapAlloc.ARM64.OS.profile]
  have arg : field os.profile a.b 0 = s.sp := by
    rw [field,work];simp
  have cell0 := g.slot (i := 0) (by decide) (by decide)
  have value : field os.profile a.b 8 = s.sp + 8 := by
    rw [field,work];rfl
  have cell8 := g.slot (i := 8) (by decide) (by decide)
  have cap : field os.profile a.b 16 = s.sp + 16 := by
    rw [field,work];rfl
  have cell16 := g.slot (i := 16) (by decide) (by decide)
  have cur : field os.profile a.b 24 = s.sp + 24 := by
    rw [field,work];rfl
  have cell24 := g.slot (i := 24) (by decide) (by decide)
  have out : field os.profile a.b 32 = s.sp + 32 := by
    rw [field,work];rfl
  have child : a.b.childSP os.profile = s.sp := by
    rw [Buffers.childSP,stackSize,← sp];simp

  have aligned : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [sp]
    exact g.fp_aligned
  let u1 := opf9000fe0 s
  have r0 := putAt0 (k := k) e p aligned
    (p.frame.write e _ _ (.inr (.inr (by change inside (a.b.scratch os.profile) (s.sp+24) 8; rw [← cur]; exact cell24.write))))
  obtain ⟨f0,m0⟩ := store_at e p.frame (t := u1) (w := dst)
    (.inr cell24.write) (by rw [cur, ← dest];rfl)
  have p1 : At a u1 (putBegin k + 4) := by
    refine ⟨?_,p.live,f0⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u2 := opa9000be1 u1
  have r1 := putAt4 (k := k) e p1 aligned
    (p1.frame.write e _ _ (.inr (.inr (by change inside (a.b.scratch os.profile) s.sp 8; rw [← arg]; exact cell0.write))))
    (p1.frame.write e _ _ (.inr (.inr (by change inside (a.b.scratch os.profile) (s.sp+8) 8; rw [← value]; exact cell8.write))))

  let mid := {u1 with mem := u1.mem.write64 s.sp (reg s 1)}
  obtain ⟨fm,m1⟩ := store_at e p1.frame (t := mid) (w := BitVec.ofNat 64 key.val)
    (.inr cell0.write) (by rw [arg, ← id])
  obtain ⟨f1,m2⟩ := store_at e fm (t := u2) (w := BitVec.ofNat 64 v.val)
    (.inr cell8.write) (by rw [value, ← val];rfl)
  have p2 : At a u2 (putBegin k + 8) := by
    refine ⟨?_,p.live,f1⟩
    change u1.pc + BitVec.ofNat 64 4 = _
    rw [p1.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u3 := op910003e0 u2
  have r2 := putAt8 (k := k) e p2
  have p3 : At a u3 (putBegin k + 12) := by
    refine ⟨?_,p.live,p2.frame⟩
    change u2.pc + BitVec.ofNat 64 4 = _
    rw [p2.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u4 := op910023e1 u3
  have r3 := putAt12 (k := k) e p3
  have p4 : At a u4 (putBegin k + 16) := by
    refine ⟨?_,p.live,p3.frame⟩
    change u3.pc + BitVec.ofNat 64 4 = _
    rw [p3.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u5 := op910043e2 u4
  have r4 := putAt16 (k := k) e p4
  have p5 : At a u5 (putBegin k + 20) := by
    refine ⟨?_,p.live,p4.frame⟩
    change u4.pc + BitVec.ofNat 64 4 = _
    rw [p4.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u6 := op910083e3 u5
  have r5 := putAt20 (k := k) e p5
  have p6 : At a u6 (putBegin k + 24) := by
    refine ⟨?_,p.live,p5.frame⟩
    change u5.pc + BitVec.ofNat 64 4 = _
    rw [p5.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let t := callWriter k u6
  have jump : u6.pc + displacement k = a.b.child .integer := by
    rw [p6.pc];exact toPut e k
  have resume : u6.pc+4 = continuation (a.calls k) := by
    rw [p6.pc,fromPut e k,BitVec.add_assoc,show (4 : Address) = BitVec.ofNat 64 4 by rfl,← BitVec.ofNat_add]
  have r6 := putAt24 (k := k) e p6
  have path := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6))))))
  have data : Deposited os.profile a.b (bytes s.mem) (bytes t.mem) key v dst := by
    change Deposited os.profile a.b (bytes s.mem) (bytes u2.mem) key v dst
    rw [m2,m1,m0]
    exact g.deposited _ _ _ _ room
  refine ⟨t,?_,⟨p6.frame,jump,p.live,child.symm,arg.symm,value.symm,cap.symm,out.symm,?_,?_,?_,resume⟩,
    data,rfl,?_⟩
  · simp only [sendLog,arg,cur]
    exact path
  · rw [read_word _ _ cell0.fit,data.idWord]
  · rw [read_word _ _ cell8.fit,data.valueWord]
  · rw [read_word _ _ cell16.fit,data.available]
  · intro j hj lt
    change (((((s.regs.write 0 _).write 1 _).write 2 _).write 3 _).write 30 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 30 by bv_omega),
      if_neg (show j ≠ 3 by bv_omega),if_neg (show j ≠ 2 by bv_omega),if_neg (show j ≠ 1 by bv_omega),if_neg (show j ≠ 0 by bv_omega)]

end Quic.TPWrite.ARM64
