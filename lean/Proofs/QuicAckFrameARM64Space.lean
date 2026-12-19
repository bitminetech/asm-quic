import Proofs.QuicAckFrameARM64Delay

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
def spaceLog (b : Buffers) : List Event :=
  [⟨b.entry + 172,4,[]⟩,
   ⟨b.entry + 176,4,[(.read,b.request+16,8)]⟩,
   ⟨b.entry + 180,4,[]⟩,
   ⟨b.entry + 184,4,[]⟩]

def timePC (x : Input) := if x.space = 2 then 188 else 220

theorem spaceStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p43 : At a s 172) (q : Accum a x 0 n bs s) :
    ∃ t, Runs a (spaceLog a.b) s t ∧ At a t (timePC x) ∧
      Accum a x 0 n bs t ∧ reg t 1 = 0 := by
  have w := h.spaceWord e.geometry (mem := bytes s.mem) (fun y hy => p43.frame.outside y hy)

  have read : s.mem.canRead (reg s 20+16) 8 = true := by
    rw [q.cursor.request]
    exact Framed.read e p43.frame _ _ w.scope
  have value : s.mem.read64 (reg s 20+16) = BitVec.ofNat 64 x.space := by
    rw [q.cursor.request,read_word _ _ w.fit,w.value]
  let u44 := opd2800001 s
  have r43 := site43 e p43
  have p44 : At a u44 176 := by
    refine ⟨?_,p43.live,p43.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p43.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u45 := opf9400a89 u44
  have r44 := site44 e p44 read
  have p45 : At a u45 180 := by
    refine ⟨?_,p44.live,p44.frame⟩
    change u44.pc + BitVec.ofNat 64 4 = _
    rw [p44.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u46 := opf100093f u45
  have r45 := site45 e p45
  have p46 : At a u46 184 := by
    refine ⟨?_,p45.live,p45.frame⟩
    change u45.pc + BitVec.ofNat 64 4 = _
    rw [p45.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have r46 := site46 e p46
  have path := r43.append (r44.append (r45.append (r46)))
  have keep : Accum a x 0 n bs u46 := q.same rfl rfl rfl rfl (by
    intro j hi
    change ((s.regs.write 1 _).write 9 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 1 by bv_omega),
      if_neg (show j ≠ 9 by bv_omega)])

  have test : ConditionHolds .NE u46.pstate = decide (x.space ≠ 2) := by
    change ConditionHolds .NE (AddWithCarry64 (s.mem.read64 (reg s 20+16)) (~~~(2 : Address)) true).2 = _
    rw [cmpNE,value]
    have eq : BitVec.ofNat 64 x.space ≠ (2 : Address) ↔ x.space ≠ 2 := by
      rw [Ne,← BitVec.toNat_inj,spaceNat h.valid];rfl
    simp only [eq]
  have request : reg u44 20 = a.b.request := q.cursor.request
  simp only [observe,request] at path
  unfold op54000121 at path
  simp only [test,decide_eq_true_eq] at path
  by_cases app : x.space = 2
  · rw [timePC,if_pos app]
    simp only [if_neg (show ¬ x.space ≠ 2 from fun ne => ne app)] at path
    refine ⟨_,path,⟨?_,p46.live,p46.frame⟩,keep.same rfl rfl rfl rfl (fun _ _ => rfl),rfl⟩
    change u46.pc + 4 = _
    rw [p46.pc,BitVec.add_assoc];rfl
  · rw [timePC,if_neg app]
    simp only [if_pos app] at path
    refine ⟨_,path,⟨?_,p46.live,p46.frame⟩,keep.same rfl rfl rfl rfl (fun _ _ => rfl),rfl⟩
    change u46.pc + 36 = _
    rw [p46.pc,BitVec.add_assoc];rfl

theorem spaceScope (e : Loaded l a) (h : Inputs a.b (original a) x) :
    Scoped os.profile a.b (spaceLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold spaceLog
  refine Scoped.cons (g.observed (d := 172) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 176) (w := 4) (by rw [len];decide) (by decide) (singleAccess ((h.spaceWord e.geometry (mem := original a) (fun _ _ => rfl)).scope))) ?_
  refine Scoped.cons (g.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 184) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.ARM64
