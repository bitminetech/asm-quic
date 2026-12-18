import Proofs.QuicFrameCloseProgress

namespace Quic.FrameClose.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamLost.Linked (Incoming)
open Quic.Lookup (atByte Holds Loan)
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {p : Profile} {b : Buffers} {d : Nat} {l : Load p} {c : Calls p}

def sourceSite (p : Profile) : Incoming :=
  (V3.Linked.sites p)[3]'(by cases p <;> decide +kernel)

def decoderOff (p : Profile) := if p.stack = 8 then 22 else 36

def sourceOff (p : Profile) := decoderOff p - (sourceSite p).prefixBytes.length

theorem decoderCall (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) :
    c.decoder.actualCall = b.entry + BitVec.ofNat 64 (decoderOff p) := by
  have h : (linkMap p).decoder.site = (linkMap p).entry + BitVec.ofNat 64 (decoderOff p) := by
    cases p <;> decide +kernel
  rw [c.decoder.callIdentity,e.entry,l.entryIdentity,link,r.decoder.2.1,r.decoder.2.2,h]
  ac_rfl

theorem decoderResume (b : Buffers) (p : Profile) :
    b.decoderRet p = atByte (b.entry + BitVec.ofNat 64 (decoderOff p)) p.callLength := by
  rw [atByte,BitVec.add_assoc]
  cases p <;> rfl

theorem sourceBase (b : Buffers) (p : Profile) :
    ((b.args p).source p (sourceSite p)).base = b.entry + BitVec.ofNat 64 (sourceOff p) := by
  change b.decoderRet p - _ - _ = _
  rw [decoderResume,atByte,BitVec.add_sub_cancel,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  cases p <;> rfl

theorem sourceInside (g : Geometry p b) :
    inside (b.code p) ((b.args p).source p (sourceSite p)).base (sourceSite p).window.length := by
  rw [sourceBase]
  exact inside_offset g.code (d := sourceOff p)
    (by change sourceOff p + _ ≤ (fetchImage p).length; cases p <;> decide +kernel)
    (by cases p <;> decide +kernel)

theorem imageWindow {text window : List UInt8} {v : Address} {read : Address → BitVec 8}
    (image : readsImage read v text) (eq : window = (text.drop d).take window.length) :
    readsImage read (v + BitVec.ofNat 64 d) window := by
  intro i hi
  have bound : d + i < text.length := by
    have len := congrArg List.length eq
    simp only [List.length_take,List.length_drop] at len
    omega
  rw [BitVec.add_assoc,←BitVec.ofNat_add,image _ bound]
  have h := congrArg (fun t : List UInt8 => t[i]?) eq
  simp only [List.getElem?_take,if_pos hi,List.getElem?_drop,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem bound] at h
  exact congrArg UInt8.toBitVec (Option.some.inj h.symm)

theorem sourceHolds {read : Address → BitVec 8}
    (image : readsImage read b.entry (fetchImage p)) :
    Holds read ((b.args p).source p (sourceSite p)).base (sourceSite p).window := by
  rw [sourceBase]
  exact imageWindow image (by cases p <;> decide +kernel)

theorem decoderResumeInside (g : Geometry p b) :
    (b.code p).Contains (b.decoderRet p) := by
  apply g.site (d := if p.stack = 8 then 27 else 40)
  change _ < (fetchImage p).length
  cases p <;> decide +kernel

theorem headerInside (b : Buffers) : inside b.input b.request 16 := by
  simp [inside,Buffers.input]

theorem outputInside (g : Geometry p b) : inside (b.scratch p) (b.output p) 32 := by
  rw [Geometry.output_eq]
  exact g.frameWord (by cases p <;> decide) (by decide)

theorem outputStack (g : Geometry p b) : inside (b.stack p) (b.output p) 32 :=
  Geometry.inStack (outputInside g)

theorem callBelow (g : Geometry p b) :
    (b.childSP p).toNat + p.stack = (b.fp p).toNat := by
  have := g.fp_nat
  have h := g.below
  unfold writable at h
  rw [g.child_nat]
  omega

theorem slotBelow (g : Geometry p b) :
    ((b.args p).stack p).Disjoint (b.args p).result := by
  intro v hs ht
  have := callBelow g
  have low := g.output.2.1
  change (Region.mk (b.childSP p) p.stack).Contains v at hs
  change (Region.mk (b.output p) 32).Contains v at ht
  simp only [Region.Contains] at hs ht
  omega

theorem decoderRead (g : Geometry p b) {r : Region}
    (mem : r ∈ [(b.args p).bytes,(b.args p).header,(b.args p).stack p])
    {v : Address} (h : r.Contains v) : Readable p b v ∧ ¬ (b.args p).result.Contains v := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  have avoid (yes : (b.args p).result.Contains v) : (b.stack p).Contains v :=
    submem (outputStack g) yes
  rcases mem with rfl|rfl|rfl
  · exact ⟨.inl h,fun q => g.inputs _ (by simp : b.wire ∈ _) _ (by simp) v h (avoid q)⟩
  · have input := submem (headerInside b) h
    exact ⟨.inr (.inr (.inl input)),fun q => g.eventApart (by simp) v input (avoid q)⟩
  · exact ⟨.inr (.inr (.inr (.inr (submem (Geometry.inStack g.nested) h)))), slotBelow g v h⟩

def decoderLoan (p : Profile) (b : Buffers) : Loan :=
  ⟨Readable p b, Writable p b, Readable p b, Executable p b, []⟩

def decoderData (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) (g : Geometry p b) : V3.Data p where
  a := b.args p
  l := c.decoder
  e := sourceSite p
  loan := decoderLoan p b
  site := List.getElem_mem _
  origin := by rw [r.decoder.1]; cases p <;> rfl
  call := by rw [r.decoder.2.1]; cases p <;> decide +kernel
  pc := e.decoder.symm
  resume := by rw [decoderCall e r link]; exact decoderResume b p
  ordered := g.ordered
  cap := g.cap
  aligned := ⟨g.packetAlign,g.requestAlign,g.output.2.2,g.child_aligned⟩
  packet := g.packetValid
  bounds := subvalid g.event (headerInside b)
  output := subvalid g.scratch (outputInside g)
  stack := by
    change (b.childSP p).toNat + p.stack < _
    rw [callBelow g]
    exact BitVec.isLt _
  disjoint := fun _ mem _ h => (decoderRead g mem h).2
  text := by
    intro z hz
    have data : z.Valid ∧ ∀ v, z.Contains v → Executable p b v := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · have mem : b.decoderCode p ∈ b.images p := by simp [Buffers.images]
        exact ⟨g.executable mem,fun _ h => ⟨_,mem,h⟩⟩
      · exact ⟨subvalid g.code (sourceInside g),fun _ h =>
          ⟨b.code p,by simp [Buffers.images],submem (sourceInside g) h⟩⟩
    exact ⟨data.1, fun _ hx hy => (g.codeProtected (data.2 _ hx)).2
      (submem (outputInside g) hy),data.2⟩
  ret := by
    have dis : (b.code p).Disjoint (b.decoderCode p) :=
      (List.pairwise_cons.mp g.images_apart).1 _ List.mem_cons_self
    exact dis _ (decoderResumeInside g)
  reads := fun _ mem _ h => ⟨(decoderRead g mem h).1,(decoderRead g mem h).1⟩
  writes := fun _ h => ⟨.inr (submem (outputInside g) h),
    .inr (.inr (.inr (.inr (submem (outputStack g) h))))⟩
  concurrent := by intro pair h; cases h

end Quic.FrameClose.Registered
