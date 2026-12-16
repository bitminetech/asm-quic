import Proofs.QuicDetectLossBinding
import Expected.QuicRecordAtContract
import Expected.QuicCCLostContract
import Expected.QuicPersistentCongestionLinked

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {read : Address → BitVec 8} {conn : Address}

def recordSite (pr : Profile) :=
  (RecordAt.Registered.incoming pr)[4]?.getD ⟨0,[],[]⟩

def recordBlock (pr : Profile) : Address × List UInt8 :=
  let q := recordSite pr
  ((Site.record.edge pr).site,q.call ++ q.continuation)

theorem recordFacts (pr : Profile) :
    (Site.record.edge pr).site = ((linkMap pr).entry + BitVec.ofNat 64 (Site.record.target pr)) +
      BitVec.ofNat 64 (recordSite pr).offset ∧
    recordSite pr ∈ RecordAt.Registered.incoming pr ∧ partOf pr (recordBlock pr) = true := by
  cases pr <;> exact ⟨rfl,by
    iterate 4 apply List.mem_cons_of_mem
    exact List.mem_cons_self,by decide +kernel⟩

theorem Bound.record_linked (h : Bound d p) (g : Geometry pr p)
    (im : readsImage read p.entry (fetchImage pr)) :
    RecordAt.Registered.LinkedCall pr (d.load .record) read := by
  obtain ⟨site,mem,fit⟩ := recordFacts pr
  obtain ⟨_,_,_,bytes⟩ := h.covered g .record im _ fit
  refine ⟨recordSite pr,mem,?_,?_⟩
  · rw [d.call,d.destination,site]
  · rw [(d.load _).callIdentity,d.call]
    exact bytes

private theorem displacement {load : Load pr} {distance : Nat}
    (eq : load.linkedCall = load.linkedEntry - BitVec.ofNat 64 distance) :
    load.displacement = BitVec.ofNat 64 distance := by
  have h := load.linkedTarget
  rw [eq] at h
  bv_omega

private theorem connection_apart {start : Address} {len : Nat}
    (g : Geometry pr p) (range : inside p.ram conn CCLost.connectionSize)
    (v : (Region.mk start len).Valid) (sep : p.ram.Disjoint ⟨start,len⟩) :
    CCLost.Apart conn CCLost.connectionSize start len := by
  intro i hi j hj eq
  have hit := offset_in g.stateValid range hi
  rw [eq] at hit
  exact sep _ hit (offset_in v (show inside ⟨start,len⟩ start len from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) hj)

def congestionBlock (pr : Profile) : Address × List UInt8 :=
  let q := CCLost.Registered.incoming pr
  ((Site.congestion.edge pr).site,q.call ++ q.continuation)

theorem congestionFacts (pr : Profile) :
    (Site.congestion.edge pr).site = (linkMap pr).entry +
      BitVec.ofNat 64 (Site.congestion.target pr) -
      BitVec.ofNat 64 (CCLost.Registered.incoming pr).distance ∧
    partOf pr (congestionBlock pr) = true := by
  cases pr <;> exact ⟨rfl,by decide +kernel⟩

theorem Bound.cc_linked (h : Bound d p) (g : Geometry pr p)
    (im : readsImage read p.entry (fetchImage pr))
    (range : inside p.ram conn CCLost.connectionSize) :
    CCLost.Registered.LinkedCall pr (d.load .congestion) read conn := by
  obtain ⟨site,fit⟩ := congestionFacts pr
  obtain ⟨v,sep,_,bytes⟩ := h.covered g .congestion im _ fit
  have eq : (d.load .congestion).linkedCall = (d.load .congestion).linkedEntry -
      BitVec.ofNat 64 (CCLost.Registered.incoming pr).distance := by
    rw [d.call,d.destination,site]
  refine ⟨eq,displacement eq,?_⟩
  rw [(d.load _).callIdentity,d.call]
  exact ⟨v,connection_apart g range v sep,bytes⟩

open Quic.PersistentCongestion.Linked (CallerImage linkedEntry incoming)

def persistentBlock (pr : Profile) : Address × List UInt8 :=
  let q := incoming pr
  ((Site.persistent.edge pr).site - BitVec.ofNat 64 q.setup.length,
    q.setup ++ q.call ++ q.continuation)

theorem persistentFacts (pr : Profile) :
    (linkMap pr).entry + BitVec.ofNat 64 (Site.persistent.target pr) = linkedEntry pr ∧
    (Site.persistent.edge pr).site = linkedEntry pr - BitVec.ofNat 64 (incoming pr).distance ∧
    partOf pr (persistentBlock pr) = true := by
  cases pr <;> exact ⟨rfl,rfl,by decide +kernel⟩

theorem Bound.persistent_linked (h : Bound d p) (g : Geometry pr p)
    (im : readsImage read p.entry (fetchImage pr))
    (range : inside p.ram conn CCLost.connectionSize) :
    CallerImage (d.load .persistent) read conn := by
  obtain ⟨dest,site,fit⟩ := persistentFacts pr
  obtain ⟨v,sep,_,bytes⟩ := h.covered g .persistent im _ fit
  have entry := (d.destination .persistent).trans dest
  have eq := (d.call .persistent).trans site
  have pc : (d.load .persistent).actualCall - BitVec.ofNat 64 (incoming pr).setup.length =
      (persistentBlock pr).1 + (d.load .persistent).slide := by
    rw [(d.load _).callIdentity,d.call]
    unfold persistentBlock
    dsimp only
    bv_omega
  refine ⟨entry,eq,displacement (by rw [entry]; exact eq),?_⟩
  dsimp only
  rw [pc]
  exact ⟨v,connection_apart g range v sep,bytes⟩

end Quic.DetectLoss.Registered
