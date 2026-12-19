import Proofs.QuicAckFrameARM64Elapsed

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

variable {bs : List UInt8}
def scaleLog (b : Buffers) : List Event :=
  [⟨b.entry + 204,4,[]⟩,
   ⟨b.entry + 208,4,[]⟩,
   ⟨b.entry + 212,4,[]⟩,
   ⟨b.entry + 216,4,[]⟩]

def scaledLog (b : Buffers) (_x : Input) :=
  scaleLog b

theorem scaleStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p51 : At a s 204) (q : Accum a x 0 n bs s)
    (arg : reg s 1 = (BitVec.ofNat 64 (elapsed x))) :
    ∃ t, Runs a (scaledLog a.b x) s t ∧ At a t 220 ∧
      Accum a x 0 n bs t ∧ reg t 1 = (BitVec.ofNat 64 (limited x)) := by
  have bound : (1073741823 : Address).toNat = 1073741823 := rfl
  let u52 := opd343fc21 s
  have r51 := site51 e p51
  have p52 : At a u52 208 := by
    refine ⟨?_,p51.live,p51.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p51.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u53 := opb24077e9 u52
  have r52 := site52 e p52
  have p53 : At a u53 212 := by
    refine ⟨?_,p52.live,p52.frame⟩
    change u52.pc + BitVec.ofNat 64 4 = _
    rw [p52.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u54 := opeb09003f u53
  have r53 := site53 e p53
  have p54 : At a u54 216 := by
    refine ⟨?_,p53.live,p53.frame⟩
    change u53.pc + BitVec.ofNat 64 4 = _
    rw [p53.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u55 := op9a899021 u54
  have r54 := site54 e p54
  have p55 : At a u55 220 := by
    refine ⟨?_,p54.live,p54.frame⟩
    change u54.pc + BitVec.ofNat 64 4 = _
    rw [p54.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have value : reg u54 1 = BitVec.ofNat 64 (scaled x) := by
    change reg s 1 >>> 3 = _
    rw [arg,scaledWord h.valid]
  have test : ConditionHolds .LS u54.pstate = decide (scaled x ≤ 1073741823) := by
    change ConditionHolds .LS (AddWithCarry64 (reg u54 1) (~~~(1073741823 : Address)) true).2 = _
    rw [cmpLS,value,scaledNat h.valid,bound]
  refine ⟨u55,r51.append (r52.append (r53.append (r54))),p55,q.same rfl rfl rfl rfl (by
    intro j hi
    change (((s.regs.write 1 _).write 9 _).write 1 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 1 by bv_omega),
      if_neg (show j ≠ 9 by bv_omega)]),?_⟩
  change (if ConditionHolds .LS u54.pstate then reg u54 1 else (1073741823 : Address)) = _
  simp only [test,decide_eq_true_eq,value,limited]
  split
  next le => rw [Nat.min_eq_left le]
  next gt => rw [Nat.min_eq_right (by omega)];rfl

theorem scaleScope (e : Loaded l a) : Scoped os.profile a.b (scaleLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold scaleLog
  refine Scoped.cons (g.observed (d := 204) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 208) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 216) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem scaledScope (e : Loaded l a) (x : Input) :
    Scoped os.profile a.b (scaledLog a.b x) := scaleScope e

end Quic.AckFrame.ARM64
