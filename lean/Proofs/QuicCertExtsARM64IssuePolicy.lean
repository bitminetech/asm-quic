import Proofs.QuicCertExtsARM64Fill

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



variable {d : Target} {i start : Nat} {critical : Bool}
variable {x y z : UInt8}

def issuePolicyLog (b : Buffers) (os : OS) : List Event :=
  [⟨b.entry + 676,4,[]⟩,
   ⟨b.entry + 680,4,[]⟩,
   ⟨b.entry + 684,4,[]⟩,
   ⟨b.entry + 688,4,[]⟩]

theorem issuePolicyScope (e : Loaded load a) :
    Scoped os.profile a.b (issuePolicyLog a.b os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 676) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 680) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 684) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 688) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem issuePolicy (e : Loaded load a) (c : ForPolicy a s 676 d i)
    (data : PolicyData os.profile a.b (bytes s.mem) x y z) :
    ∃ t, Runs a (issuePolicyLog a.b os) s t ∧ Framed a t ∧ Bank a (bytes t.mem) ∧ Kept s t ∧
      PolicyStaged a t [x,y,z] ∧ ChangedWithin (workStart os.profile a.b) ((a.b.stage os.profile).toNat)
        (bytes s.mem) (bytes t.mem) := by
  have g := e.geometry
  have h := c.ready.active
  have fit := subvalid g.stack (g.slotInside (off := 72) (n := 8) (by decide) (by decide)).2
  have p := h.atPC
  let u170 := op910103e0 s
  have r169 := site169 e p
  have p170 : At a u170 680 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u171 := op910123e1 u170
  have r170 := site170 e p170
  have p171 : At a u171 684 := by
    refine ⟨?_,p170.live,p170.frame⟩
    change u170.pc + 4 = _
    rw [p170.pc,BitVec.add_assoc]
    rfl
  let u172 := op910143e2 u171
  have r171 := site171 e p171
  have p172 : At a u172 688 := by
    refine ⟨?_,p171.live,p171.frame⟩
    change u171.pc + 4 = _
    rw [p171.pc,BitVec.add_assoc]
    rfl
  have run := r169.append (r170.append (r171))
  have slot64 : s.sp + 64 = a.b.slot os.profile 64 := by
    rw [h.stack];exact slotAt a.b os 64
  have slot72 : s.sp + 72 = a.b.slot os.profile 72 := by
    rw [h.stack];exact slotAt a.b os 72
  have slot80 : s.sp + 80 = a.b.slot os.profile 80 := by
    rw [h.stack];exact slotAt a.b os 80

  have jump : u172.pc+128 = a.b.policyEntry := by
    rw [p172.pc,e.link.policyTarget,BitVec.add_assoc];cases os <;> rfl
  have ret : u172.pc+4 = a.b.policyResume os.profile := by
    rw [p172.pc,BitVec.add_assoc];cases os <;> rfl
  let t := op94000020 u172
  have path := run.append (site172 e p172)
  have kept : Kept s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have stack : s.sp = a.b.childSP os.profile := by
    rw [h.stack,frame_eq _ os];cases os <;> simp [Buffers.childSP,Quic.DerNext.ARM64.OS.profile,Profile.stack]
  have f : Framed a t := p.frame
  refine ⟨t,?_,f,h.bank,kept,⟨jump,stack,ret,p.live,slot64,slot72,slot80,
    ?_,?_,f.text e,fun v n ok => Framed.read e f _ _ (.inr (.inr ok)),
    fun v n ok => Framed.write e f _ _ (.inr ok)⟩,ChangedWithin.refl _ _ _⟩
  · exact path
  · change (s.mem.read64 (a.b.slot os.profile 72)).toNat = _
    rw [read_word _ _ fit,data.count];rfl
  · exact data.slice s.mem.read8 (fun v => by simp [bytes,Quic.HeapFree.ARM64.bytes,v.isLt])

end Quic.CertExts.ARM64
