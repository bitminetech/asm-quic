import Expected.QuicOnClientHelloSignature
import Proofs.QuicOnClientHelloSlots
import Proofs.QuicOnClientHelloScratchCopy

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.SigalgsOk (Public EntryGeometry imageExtent region)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (submem)
open Quic.TPRead (Wire)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

def signatureResume : Profile → Nat
  | .linuxRV => 1214
  | .linuxArm | .windowsArm | .macosArm => 1744
  | _ => 2178

def signatureOffset : Profile → Nat
  | .linuxRV => 1968
  | .linuxArm | .windowsArm | .macosArm => 2608
  | _ => 2784

def signaturePublic (p : Profile) (b : Buffers) (payload : Wire) : Public :=
  ⟨b.child .signature,b.stage,slot p b 0,slot p b 8,b.fp p - BitVec.ofNat 64 p.stack,
    plus b.entry (signatureResume p),payload.length,payload⟩

theorem signaturePresent (p : Profile) : used p .signature := by
  unfold used
  cases p <;> decide +kernel

variable {p : Profile} {b : Buffers} {calls : Calls p} {l : Load p}

theorem signatureBase (loc : Located l calls b) :
    b.child .signature = (calls (signatureSite p)).actualEntry := by
  have h := loc.child (signatureSite p)
  rw [show (callSite (signatureSite p)).kind = .signature by cases p <;> rfl] at h
  exact h

theorem signatureIdentity (link : Resolved l calls) :
    (calls (signatureSite p)).linkedEntry = SigalgsOk.linkedEntry p ∧
    ∃ c, (calls (signatureSite p)).linkedCall = SigalgsOk.linkedCall p c := by
  obtain ⟨base,site,_⟩ := link (signatureSite p)
  rw [base,site]
  exact ⟨by cases p <;> rfl,.clientHello,by cases p <;> rfl⟩

theorem signatureAddresses (loc : Located l calls b) (link : Resolved l calls)
    (entry : l.linkedEntry = (linkMap p).entry) :
    b.child .signature = b.entry - BitVec.ofNat 64 (signatureOffset p) ∧
    SigalgsOk.callReturn (calls (signatureSite p)) = plus b.entry (signatureResume p) := by
  have target : (callSite (signatureSite p)).entry =
      (linkMap p).entry - BitVec.ofNat 64 (signatureOffset p) := by cases p <;> rfl
  have back : (callSite (signatureSite p)).edge.site + BitVec.ofNat 64 p.callLength =
      (linkMap p).entry + BitVec.ofNat 64 (signatureResume p) := by cases p <;> rfl
  have swap (x s d : Address) : x+s+d = x+d+s := by
    rw [BitVec.add_assoc,BitVec.add_comm s,← BitVec.add_assoc]
  obtain ⟨base,site,slide⟩ := link (signatureSite p)
  rw [signatureBase loc,(calls _).entryIdentity,SigalgsOk.callReturn,(calls _).callIdentity,
    base,site,slide,loc.entry,l.entryIdentity,entry,target,plus,swap _ l.slide _,back]
  constructor
  · bv_omega
  · exact (swap _ _ _).symm

theorem signatureOutside (loc : Located l calls b) (link : Resolved l calls)
    (entry : l.linkedEntry = (linkMap p).entry) :
    ¬ (region (calls (signatureSite p)).actualEntry (imageExtent p)).Contains
      (SigalgsOk.callReturn (calls (signatureSite p))) := by
  obtain ⟨base,site⟩ := signatureAddresses loc link entry
  rw [← signatureBase loc,base,site]
  have gap : imageExtent p ≤ ((b.entry + BitVec.ofNat 64 (signatureResume p)) -
      (b.entry - BitVec.ofNat 64 (signatureOffset p))).toNat := by
    have diff (x y z : Address) : x + y - (x - z) = y + z := by bv_omega
    rw [diff]
    cases p <;> decide
  intro h
  simp only [Region.Contains,region,plus] at h
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h.1)] at gap
  omega

theorem Geometry.signature (g : Geometry p b) (payload : Wire) (fit : payload.length ≤ 4080)
    (code : (region (b.child .signature) (imageExtent p)).Valid)
    (apart : (b.stack p).Disjoint (region (b.child .signature) (imageExtent p))) :
    EntryGeometry p (signaturePublic p b payload) := by
  have output := g.slotInside (i := 8) (n := 8) (by omega) (by decide)
  have loc := g.slotNat (i := 8) (by omega)
  have zero := g.slotNat (i := 0) (by omega)
  have sp := g.nested_sp
  have low := g.below
  have addr := g.fp_nat
  unfold writable depth at low
  have ret := inside_offset g.code (d := signatureResume p) (w := if p.stack = 8 then 1 else 4)
    (by simp only [Buffers.code];cases p <;> decide +kernel) (by split <;> decide)
  have sub : Quic.HeapFree.Registered.inside b.staging b.stage payload.length := by
    simp only [Quic.HeapFree.Registered.inside,Buffers.staging]
    omega
  have span : (region b.stage payload.length).Valid := by
    have valid := g.staging
    simp only [Region.Valid,Buffers.staging,region] at valid ⊢
    omega
  refine ⟨span,g.slotValid (by omega) (by decide),g.slotValid (by omega) (by decide),
    ?_,code,g.stage_aligned,g.slotAligned (by omega) (by decide),
    g.slotAligned (by omega) (by decide),?_,?_,?_,?_,?_⟩
  · simp only [Region.Valid,region,signaturePublic];omega
  · intro v h live;exact g.workApart v (submem (scratchStack _ _) (submem output h)) (submem sub live)
  · intro v h h';simp only [Region.Contains,region,signaturePublic] at h h';omega
  · intro v h h';simp only [Region.Contains,region,signaturePublic] at h h';omega
  · intro v h;exact apart v (submem (scratchStack _ _) (submem output h))
  · intro v h h';exact g.stackApart v (submem (scratchStack _ _) (submem output h)) (submem ret h')

end Quic.OnClientHello.Registered
