import Expected.QuicOnClientHelloProtocol
import Proofs.QuicOnClientHelloSlots
import Proofs.QuicOnClientHelloScratchCopy

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.AlpnLibp2p (Public EntryGeometry imageExtent region)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (submem)
open Quic.TPRead (Wire)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

def protocolResume : Profile → Nat
  | .linuxRV => 1280
  | .linuxArm | .windowsArm | .macosArm => 1836
  | _ => 2260

def protocolOffset : Profile → Nat
  | .linuxRV => 2128
  | .linuxArm | .windowsArm | .macosArm => 2816
  | _ => 2928

def protocolPublic (p : Profile) (b : Buffers) (payload : Wire) : Public :=
  ⟨b.child .alpn,b.stage,slot p b 0,slot p b 8,b.fp p - BitVec.ofNat 64 p.stack,
    plus b.entry (protocolResume p),payload.length,payload⟩

theorem protocolPresent (p : Profile) : used p .alpn := by
  unfold used
  cases p <;> decide +kernel

variable {p : Profile} {b : Buffers} {calls : Calls p} {l : Load p}

theorem protocolBase (loc : Located l calls b) :
    b.child .alpn = (calls (protocolSite p)).actualEntry := by
  have h := loc.child (protocolSite p)
  rw [show (callSite (protocolSite p)).kind = .alpn by cases p <;> rfl] at h
  exact h

theorem protocolIdentity (link : Resolved l calls) :
    (calls (protocolSite p)).linkedEntry = AlpnLibp2p.linkedEntry p ∧
    ∃ c, (calls (protocolSite p)).linkedCall = AlpnLibp2p.linkedCall p c := by
  obtain ⟨base,site,_⟩ := link (protocolSite p)
  rw [base,site]
  exact ⟨by cases p <;> rfl,.clientHello,by cases p <;> rfl⟩

theorem protocolAddresses (loc : Located l calls b) (link : Resolved l calls)
    (entry : l.linkedEntry = (linkMap p).entry) :
    b.child .alpn = b.entry - BitVec.ofNat 64 (protocolOffset p) ∧
    AlpnLibp2p.callReturn (calls (protocolSite p)) = plus b.entry (protocolResume p) := by
  have target : (callSite (protocolSite p)).entry =
      (linkMap p).entry - BitVec.ofNat 64 (protocolOffset p) := by cases p <;> rfl
  have back : (callSite (protocolSite p)).edge.site + BitVec.ofNat 64 p.callLength =
      (linkMap p).entry + BitVec.ofNat 64 (protocolResume p) := by cases p <;> rfl
  have swap (x s d : Address) : x+s+d = x+d+s := by
    rw [BitVec.add_assoc,BitVec.add_comm s,← BitVec.add_assoc]
  obtain ⟨base,site,slide⟩ := link (protocolSite p)
  rw [protocolBase loc,(calls _).entryIdentity,AlpnLibp2p.callReturn,(calls _).callIdentity,
    base,site,slide,loc.entry,l.entryIdentity,entry,target,plus,swap _ l.slide _,back]
  constructor
  · bv_omega
  · exact (swap _ _ _).symm

theorem protocolOutside (loc : Located l calls b) (link : Resolved l calls)
    (entry : l.linkedEntry = (linkMap p).entry) :
    ¬ (region (calls (protocolSite p)).actualEntry (imageExtent p)).Contains
      (AlpnLibp2p.callReturn (calls (protocolSite p))) := by
  obtain ⟨base,site⟩ := protocolAddresses loc link entry
  rw [← protocolBase loc,base,site]
  have gap : imageExtent p ≤ ((b.entry + BitVec.ofNat 64 (protocolResume p)) -
      (b.entry - BitVec.ofNat 64 (protocolOffset p))).toNat := by
    have diff (x y z : Address) : x + y - (x - z) = y + z := by bv_omega
    rw [diff]
    cases p <;> decide
  intro h
  simp only [Region.Contains,region,plus] at h
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h.1)] at gap
  omega

theorem Geometry.protocol (g : Geometry p b) (payload : Wire) (fit : payload.length ≤ 4080)
    (code : (region (b.child .alpn) (imageExtent p)).Valid)
    (apart : (b.stack p).Disjoint (region (b.child .alpn) (imageExtent p))) :
    EntryGeometry p (protocolPublic p b payload) := by
  have output := g.slotInside (i := 8) (n := 8) (by omega) (by decide)
  have loc := g.slotNat (i := 8) (by omega)
  have zero := g.slotNat (i := 0) (by omega)
  have sp := g.nested_sp
  have low := g.below
  have addr := g.fp_nat
  unfold writable depth at low
  have ret := inside_offset g.code (d := protocolResume p) (w := if p.stack = 8 then 1 else 4)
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
  · simp only [Region.Valid,region,protocolPublic];omega
  · intro v h live;exact g.workApart v (submem (scratchStack _ _) (submem output h)) (submem sub live)
  · intro v h h';simp only [Region.Contains,region,protocolPublic] at h h';omega
  · intro v h h';simp only [Region.Contains,region,protocolPublic] at h h';omega
  · intro v h;exact apart v (submem (scratchStack _ _) (submem output h))
  · intro v h h';exact g.stackApart v (submem (scratchStack _ _) (submem output h)) (submem ret h')

end Quic.OnClientHello.Registered
