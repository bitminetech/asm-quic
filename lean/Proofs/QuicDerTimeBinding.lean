import Proofs.QuicDerTimeGeometry

namespace Quic.DerTime.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)

variable {p : Profile} {b : Buffers} {l d : Load p}

def callOffset : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 172
  | .linuxRV => 150
  | _ => 139

theorem Resolved.identity (r : Resolved l d b) :
    d.linkedEntry = DerDigits.linkedEntry p ∧ d.linkedCall ∈ DerDigits.linkedCalls p := by
  refine ⟨r.digits,?_⟩
  rw [r.digitsCall]
  cases p <;> decide +kernel

theorem Resolved.callPC (r : Resolved l d b) :
    d.actualCall = b.entry + BitVec.ofNat 64 (callOffset p) := by
  have h : (linkMap p).digits.site = (linkMap p).entry + BitVec.ofNat 64 (callOffset p) := by
    cases p <;> decide +kernel
  rw [d.callIdentity,r.current,l.entryIdentity,r.entry,r.digitsCall,r.common,h]
  ac_rfl

theorem Resolved.resume (r : Resolved l d b) : DerDigits.callReturn d = b.resume p := by
  unfold DerDigits.callReturn
  rw [r.callPC,BitVec.add_assoc]
  cases p <;> rfl

theorem Resolved.target (r : Resolved l d b) :
    b.digitsEntry + BitVec.ofNat 64 (if p = .linuxRV then 48 else 64) = b.entry := by
  have h : DerDigits.linkedEntry p + BitVec.ofNat 64 (if p = .linuxRV then 48 else 64) =
      (linkMap p).entry := by cases p <;> decide +kernel
  rw [r.child,d.entryIdentity,r.current,l.entryIdentity,r.digits,r.entry,r.common,←h]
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

theorem Geometry.resumeInside (g : Geometry p b) :
    inside (b.code p) (b.resume p) (if p.stack = 8 then 1 else 4) := by
  unfold Buffers.resume
  apply HeapAlloc.Registered.inside_offset g.codeValid
  · change _ ≤ (fetchImage p).length
    cases p <;> decide +kernel
  · split <;> decide

structure StackFacts (p : Profile) (b : Buffers) : Prop where
  start : b.childSP p = b.stackBase p
  aligned : (b.childSP p).toNat % 16 = p.stack
  fp : (b.fp p).toNat = (b.stackBase p).toNat + p.stack
  stage : (b.fp p).toNat ≤ (b.stage p).toNat
  stop : (b.stage p).toNat + 64 ≤ b.sp.toNat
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

end Quic.DerTime.Registered
