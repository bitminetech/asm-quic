import Proofs.QuicAckFrameARM64Leave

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

def skipLog (b : Buffers) : List Event :=
  [⟨b.entry + 636,4,[]⟩]

def readyLog (b : Buffers) : List Event :=
  [⟨b.entry + 628,4,[]⟩,
   ⟨b.entry + 632,4,[]⟩]

theorem skipScope (e : Loaded l a) : Scoped os.profile a.b (skipLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold skipLog
  refine Scoped.cons (g.observed (d := 636) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem readyScope (e : Loaded l a) : Scoped os.profile a.b (readyLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold readyLog
  refine Scoped.cons (g.observed (d := 628) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 632) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem skipFrame (e : Loaded l a) (p159 : At a s 636) (c : Core a s) :
    ∃ t, Runs a (skipLog a.b ++ (answerLog a.b ++ exitLog a.b)) s t ∧
      Done 0 a (written (bytes s.mem) a.b.answer 0) t := by
  let u160 := opd2800000 s
  have r159 := site159 e p159
  have p160 : At a u160 640 := by
    refine ⟨?_,p159.live,p159.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p159.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have core : Core a u160 := by
    refine ⟨c.saved,c.sp,c.state,c.request,c.answer,c.vector,?_⟩
    · intro j hj
      refine Eq.trans ?_ (c.fixed j hj)
      change (s.regs.write 0 _).read j = _
      simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 0 by rcases hj with rfl|q <;> bv_omega)]
  obtain ⟨t,r,h⟩ := leave e p160 core 0 rfl
  exact ⟨t,r159.append r,h⟩

theorem finishFrame (e : Loaded l a) (p157 : At a s 628) {xs : List UInt8}
    (q : Accum a x i 0 xs s) :
    ∃ t, Runs a (readyLog a.b ++ (answerLog a.b ++ exitLog a.b)) s t ∧
      Done 0 a (written (bytes s.mem) a.b.answer (BitVec.ofNat 64 (x.start+xs.length))) t := by
  have c := q.cursor.toCore
  let u158 := opcb130000 s
  have r157 := site157 e p157
  have p158 : At a u158 632 := by
    refine ⟨?_,p157.live,p157.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p157.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u160 := op14000002 u158
  have jump : u158.pc + 8 = a.b.entry + BitVec.ofNat 64 640 := by
    rw [p158.pc,BitVec.add_assoc];rfl
  have p160 : At a u160 640 := ⟨jump,p158.live,p158.frame⟩
  have r158 := site158 e p158
  have core : Core a u160 := by
    refine ⟨c.saved,c.sp,c.state,c.request,c.answer,c.vector,?_⟩
    · intro j hj
      refine Eq.trans ?_ (c.fixed j hj)
      change (s.regs.write 0 _).read j = _
      simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 0 by rcases hj with rfl|q <;> bv_omega)]
  have value : reg u160 0 = BitVec.ofNat 64 (x.start+xs.length) := by
    change reg s 0 - reg s 19 = _
    rw [q.next,c.state,dest]
    bv_omega
  obtain ⟨t,r,h⟩ := leave e p160 core _ value
  have run := r157.append r158
  exact ⟨t,run.append r,h⟩

end Quic.AckFrame.ARM64
