import Proofs.QuicAckFrameARM64Sites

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


open Quic.Put24.Contract (Profile)
variable {dst : Address}
def sendLog (p : Profile) (b : Buffers) (k : Fin 6) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (putBegin k + 0),4,[(.write,b.work p,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 4),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 8),4,[(.write,b.cap p,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 12),4,[(.write,b.cursor p,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 16),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 20),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 24),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 28),4,[]⟩]


structure Sent {os : OS} (a : Invocation os) (k : Fin 6) (v : Varint) (dst : Address) (s t : State) : Prop where
  ready : Prepared a k v t
  memory : Deposited os.profile a.b (bytes s.mem) (bytes t.mem) v dst

  vector : t.vregs = s.vregs
  kept : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 30 → t.regs.read j = s.regs.read j

theorem send (e : Loaded l a) (p : At a s (putBegin k))
    (sp : s.sp = a.b.fp os.profile) (val : reg s 1 = number v) (dest : reg s 0 = dst) :
    ∃ t, Runs a (sendLog os.profile a.b k) s t ∧ Sent a k v dst s t := by
  have g := e.geometry
  have stackSize : os.profile.stack = 0 := by cases os <;> rfl
  have eq : a.b.work os.profile = s.sp := by
    rw [sp];cases os <;> simp [Buffers.work,HeapAlloc.ARM64.OS.profile]
  have cap : a.b.cap os.profile = s.sp + 8 := by
    rw [Buffers.cap,eq]

  have out : a.b.out os.profile = s.sp + 16 := by
    rw [Buffers.out,eq]
  have cur : a.b.cursor os.profile = s.sp + 32 := by
    rw [Buffers.cursor,eq]

  have aligned : s.spAligned = true := aligned_sp e (by rw [sp,frame_eq _ os])
  have child : a.b.childSP os.profile = s.sp := by
    rw [Buffers.childSP,stackSize,← sp];simp
  let u1 := opf90003e1 s
  have r0 := putAt0 (k := k) e p aligned (p.frame.write e _ _ (.inr (.inr (by change inside (a.b.scratch os.profile) s.sp 8; rw [← eq]; exact g.valueCell.write))))
  obtain ⟨f0,m0⟩ := store_at e p.frame (t := u1) (w := number v)
    (.inr g.valueCell.write) (by rw [eq, ← val];rfl)
  have p1 : At a u1 (putBegin k + 4) := by
    refine ⟨?_,p.live,f0⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u2 := opd2800102 u1
  have r1 := putAt4 (k := k) e p1
  have p2 : At a u2 (putBegin k + 8) := by
    refine ⟨?_,p.live,p1.frame⟩
    change u1.pc + BitVec.ofNat 64 4 = _
    rw [p1.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u3 := opf90007e2 u2
  have r2 := putAt8 (k := k) e p2 aligned (p2.frame.write e _ _ (.inr (.inr (by change inside (a.b.scratch os.profile) (s.sp+8) 8; rw [← cap]; exact g.capCell.write))))
  obtain ⟨f2,m2⟩ := store_at e p2.frame (t := u3) (w := 8)
    (.inr g.capCell.write) (by rw [cap];rfl)
  change bytes u3.mem = written (bytes u1.mem) (a.b.cap os.profile) 8 at m2
  have p3 : At a u3 (putBegin k + 12) := by
    refine ⟨?_,p.live,f2⟩
    change u2.pc + BitVec.ofNat 64 4 = _
    rw [p2.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u4 := opf90013e0 u3
  have r3 := putAt12 (k := k) e p3 aligned (p3.frame.write e _ _ (.inr (.inr (by change inside (a.b.scratch os.profile) (s.sp+32) 8; rw [← cur]; exact g.cursorCell.write))))
  obtain ⟨f3,m3⟩ := store_at e p3.frame (t := u4) (w := dst)
    (.inr g.cursorCell.write) (by rw [cur, ← dest];rfl)
  have p4 : At a u4 (putBegin k + 16) := by
    refine ⟨?_,p.live,f3⟩
    change u3.pc + BitVec.ofNat 64 4 = _
    rw [p3.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u5 := op910003e0 u4
  have r4 := putAt16 (k := k) e p4
  have p5 : At a u5 (putBegin k + 20) := by
    refine ⟨?_,p.live,p4.frame⟩
    change u4.pc + BitVec.ofNat 64 4 = _
    rw [p4.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u6 := op910023e1 u5
  have r5 := putAt20 (k := k) e p5
  have p6 : At a u6 (putBegin k + 24) := by
    refine ⟨?_,p.live,p5.frame⟩
    change u5.pc + BitVec.ofNat 64 4 = _
    rw [p5.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u7 := op910043e2 u6
  have r6 := putAt24 (k := k) e p6
  have p7 : At a u7 (putBegin k + 28) := by
    refine ⟨?_,p.live,p6.frame⟩
    change u6.pc + BitVec.ofNat 64 4 = _
    rw [p6.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u8 := callWriter k u7
  have jump : u7.pc + displacement k = a.b.child .put := by
    rw [p7.pc];exact toPut e k
  have resume : u7.pc+4 = continuation (a.calls k) := by
    rw [p7.pc,fromPut e k,BitVec.add_assoc,show (4 : Address) = BitVec.ofNat 64 4 by rfl,← BitVec.ofNat_add]
  have r7 := putAt28 (k := k) e p7
  have path := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7)))))))
  have data : Deposited os.profile a.b (bytes s.mem) (bytes u8.mem) v dst := by
    change Deposited os.profile a.b (bytes s.mem) (bytes u4.mem) v dst
    rw [m3,m2,m0]
    exact g.deposited _ _ _
  refine ⟨u8,?_,⟨p7.frame,data.staged,jump,p.live,child.symm,eq.symm,cap.symm,out.symm,resume⟩,
    data,rfl,?_⟩
  · simp only [sendLog,observe,eq,cap,cur]
    exact path
  · intro j hj lt
    change (((((s.regs.write 2 8).write 0 _).write 1 _).write 2 _).write 30 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 30 by bv_omega),
      if_neg (show j ≠ 2 by bv_omega),if_neg (show j ≠ 1 by bv_omega),if_neg (show j ≠ 0 by bv_omega)]

end Quic.AckFrame.ARM64
