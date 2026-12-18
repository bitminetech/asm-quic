import Proofs.QuicCertExtsGeometry

namespace Quic.CertExts.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)

variable {p : Profile} {b : Buffers} {l : Load p} {d : Calls p}

set_option maxHeartbeats 2000000

def callOffset (p : Profile) (site : Site) : Nat :=
  match p with
  | .linuxArm | .macosArm | .windowsArm => match site with
    | .wrapper => 80 | .item => 152 | .oid => 212 | .field => 416 | .octets => 500
  | .linuxRV => match site with
    | .wrapper => 68 | .item => 118 | .oid => 162 | .field => 318 | .octets => 382
  | _ => match site with
    | .wrapper => 93 | .item => 188 | .oid => 268 | .field => 508 | .octets => 617

def policyOffset : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 688
  | .linuxRV => 536
  | _ => 816

theorem Resolved.identity (r : Resolved l d b) (j : Site) :
    (d.der j).linkedEntry = DerNext.linkedEntry p ∧
    (d.der j).linkedCall ∈ DerNext.linkedCalls p := by
  refine ⟨r.parser j,?_⟩
  rw [r.derCall]
  cases p <;> cases j <;> decide +kernel

theorem Resolved.callPC (r : Resolved l d b) (j : Site) :
    (d.der j).actualCall = b.entry + BitVec.ofNat 64 (callOffset p j) := by
  have h : ((linkMap p).der j).site = (linkMap p).entry + BitVec.ofNat 64 (callOffset p j) := by
    cases p <;> cases j <;> decide +kernel
  rw [(d.der j).callIdentity,r.current,l.entryIdentity,r.entry,r.derCall,r.common,h]
  ac_rfl

theorem Resolved.resume (r : Resolved l d b) (j : Site) :
    DerNext.callReturn (d.der j) = b.resume p j := by
  unfold DerNext.callReturn
  rw [r.callPC,BitVec.add_assoc]
  cases p <;> cases j <;> rfl

theorem Buffers.different (p : Profile) (b : Buffers) {i j : Site}
    (eq : b.resume p i = b.resume p j) : i = j := by
  unfold Buffers.resume at eq
  have inj := congrArg (fun x => x - b.entry) eq
  dsimp only at inj
  rw [BitVec.add_comm,BitVec.add_sub_cancel,BitVec.add_comm,BitVec.add_sub_cancel] at inj
  have distinct : ∀ i j : Site, BitVec.ofNat 64 (callOffset p i + p.callLength) =
      BitVec.ofNat 64 (callOffset p j + p.callLength) → i = j := by
    intro i j
    cases p <;> cases i <;> cases j <;> decide
  exact distinct i j inj

theorem Resolved.target (r : Resolved l d b) :
    b.derEntry + BitVec.ofNat 64 (if p = .linuxRV then 2656 else 3072) = b.entry := by
  have h : DerNext.linkedEntry p + BitVec.ofNat 64 (if p = .linuxRV then 2656 else 3072) =
      (linkMap p).entry := by cases p <;> decide +kernel
  rw [r.child .wrapper,(d.der .wrapper).entryIdentity,r.current,l.entryIdentity,
      r.parser,r.entry,r.common,←h]
  ac_rfl

theorem Resolved.policyIdentity (r : Resolved l d b) :
    d.policy.linkedEntry = ExtUnderstood.linkedEntry p ∧
    d.policy.linkedCall = ExtUnderstood.linkedCall p := by
  refine ⟨r.policy,?_⟩
  rw [r.policyCall]
  cases p <;> decide +kernel

theorem Resolved.policyPC (r : Resolved l d b) :
    d.policy.actualCall = b.entry + BitVec.ofNat 64 (policyOffset p) := by
  have h : (linkMap p).policy.site = (linkMap p).entry + BitVec.ofNat 64 (policyOffset p) := by
    cases p <;> decide +kernel
  rw [d.policy.callIdentity,r.current,l.entryIdentity,r.entry,r.policyCall,r.policySlide,h]
  ac_rfl

theorem Resolved.policyReturn (r : Resolved l d b) :
    ExtUnderstood.callReturn d.policy = b.policyResume p := by
  unfold ExtUnderstood.callReturn
  rw [r.policyPC,BitVec.add_assoc]
  cases p <;> rfl

def policyDelta : Profile → Address
  | .linuxArm | .macosArm | .windowsArm => 816
  | .linuxRV => -80
  | _ => -64

theorem Resolved.policyTarget (r : Resolved l d b) :
    b.policyEntry = b.entry + policyDelta p := by
  have h : ExtUnderstood.linkedEntry p = (linkMap p).entry + policyDelta p := by
    cases p <;> decide +kernel
  rw [r.policyEntry,d.policy.entryIdentity,r.current,l.entryIdentity,
      r.policy,r.entry,r.policySlide,h]
  ac_rfl

theorem Geometry.stackValid (g : Geometry p b) : (b.stack p).Valid :=
  g.valid _ (by simp [Buffers.writes])

theorem Geometry.codeValid (g : Geometry p b) : (b.code p).Valid :=
  g.valid _ (by simp [Buffers.images])

theorem Geometry.parserValid (g : Geometry p b) : (b.parser p).Valid :=
  g.valid _ (by simp [Buffers.images])

theorem Geometry.stackImage (g : Geometry p b) :
    (b.stack p).Disjoint (b.code p) ∧ (b.stack p).Disjoint (b.parser p) := by
  have h := (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1
  exact ⟨h _ List.mem_cons_self,h _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem Geometry.policyValid (g : Geometry p b) : (b.policy p).Valid :=
  g.valid _ (by simp [Buffers.images])

theorem Geometry.resumeInside (g : Geometry p b) (j : Site) :
    inside (b.code p) (b.resume p j) (if p.stack = 8 then 1 else 4) := by
  unfold Buffers.resume
  apply HeapAlloc.Registered.inside_offset g.codeValid
  · change _ ≤ (fetchImage p).length
    cases p <;> cases j <;> decide +kernel
  · split <;> decide

theorem Geometry.policyInside (g : Geometry p b) :
    inside (b.code p) (b.policyResume p) (if p.stack = 8 then 1 else 4) := by
  unfold Buffers.policyResume
  apply HeapAlloc.Registered.inside_offset g.codeValid
  · change _ ≤ (fetchImage p).length
    cases p <;> decide +kernel
  · split <;> decide

structure StackFacts (p : Profile) (b : Buffers) : Prop where
  start : b.childSP p = b.stackBase p
  aligned : (b.childSP p).toNat % 16 = p.stack
  fp : (b.fp p).toNat = (b.stackBase p).toNat + p.stack
  stage : (b.fp p).toNat ≤ (b.stage p).toNat
  stop : (b.stage p).toNat + 1264 ≤ b.sp.toNat
  room : b.sp.toNat = (b.stackBase p).toNat + writable p
  alignment : (b.stage p).toNat % 8 = 0

theorem Geometry.facts (g : Geometry p b) : StackFacts p b := by
  have h := g.below
  have a := g.stackAlign
  have lt := b.sp.isLt
  have same : b.childSP p = b.stackBase p := by
    unfold Buffers.childSP Buffers.stackBase Buffers.fp writable
    simp only [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.neg_add]
  constructor
  · exact same
  all_goals
    try rw [same]
    cases p <;>
      simp [Buffers.stage,Buffers.fp,Buffers.stackBase,writable,frame,Profile.stack,
        BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat] at h a ⊢ <;> omega

end Quic.CertExts.Registered
