import Proofs.QuicNextRxKeysARM64Resident
namespace Quic.NextRxKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base a p : Address} {s t u v : State} {os : OS}


theorem First.addr (r : First base s t) : Quic.ExpandLabel.ARM64.reg t 6 = inner s :=
  congrArg Quic.ExpandLabel.Args.dst r.params

theorem First.len (r : First base s t) : (Quic.ExpandLabel.ARM64.reg t 5).toNat = 32 :=
  congrArg (fun z : Quic.ExpandLabel.Args => z.length.toNat) r.params

theorem First.apart (r : First base s t) (e : Entry base s) (h : clear s a) :
    Quic.ExpandLabel.ARM64.free t a := by
  unfold Quic.ExpandLabel.ARM64.free Quic.ExpandLabel.ARM64.stackFree
  rw [r.sp,r.addr,r.len]
  have far := h.1
  unfold free at far
  have := e.room
  unfold within
  rw [innerNat e]
  omega

theorem First.entry (r : First base s t) (e : Entry base s)
    (g : Grants os base s) : Quic.ExpandLabel.ARM64.Entry os (expandPC base) t := by
  have b := g.images t.mem r.keep.perm r.cells
  have read {a : Address} {n : Nat} (grant : Readable s.mem a n) : Readable t.mem a n :=
    fun i j fit => r.keep.readable _ _ (grant i j fit)
  have src : Quic.ExpandLabel.ARM64.reg t 0 = source (pointers base s) s.mem.read8 := congrArg Quic.ExpandLabel.Args.secret r.params
  have lab : Quic.ExpandLabel.ARM64.reg t 1 = base+17343 :=
    congrArg Quic.ExpandLabel.Args.label r.params
  have size : Quic.ExpandLabel.ARM64.reg t 2 = 7 :=
    congrArg Quic.ExpandLabel.Args.labelLen r.params
  have cnt : Quic.ExpandLabel.ARM64.reg t 4 = 0 := congrArg Quic.ExpandLabel.Args.contextLen r.params
  have lo : t.sp-1408 = inner s-1408 := by rw [r.sp]
  refine ⟨r.pc,r.live,?_,?_,?_,?_,?_,?_,?_,b.codeEnd,b.code,
    fun i hi => r.apart e (b.codeFree i hi),b.copyExtent,b.copyLoaded,
    fun i hi => r.apart e (b.copyFree i hi),?_,?_,b.shaExtent,b.shaLoaded,
    fun p hp => r.apart e (b.shaFree p hp),?_⟩
  · simpa [State.spAligned,r.sp] using innerAligned e
  · rw [r.sp,innerNat e];have := e.room;omega
  · rw [Quic.ExpandLabel.ARM64.bottom,r.sp,r.params]
    exact e.inputs.first (smaller e) (tmpSpan e 1408 (by decide))
  · rw [src];exact read g.secretRead
  · rw [lab,size];exact read g.labelRead
  · rw [cnt]
    intro i j fit
    change i+j ≤ 0 at fit
    have : j = 0 := by omega
    subst j
    rfl
  · rw [r.addr,r.len]
    intro a ha
    rw [Quic.MessageHash.ARM64.writable r.keep]
    exact g.tmpWrite _ ha
  · rw [lo];exact read g.stackRead
  · rw [lo]
    intro i j fit
    rw [Quic.MessageHash.ARM64.writable r.keep]
    exact g.stackWrite i j fit
  · intro body hb
    obtain ⟨fit,loaded,sep⟩ := b.crypto body hb
    exact ⟨fit,loaded,fun i hi => r.apart e (sep i hi)⟩


theorem First.visible {x y : State} (r : First base s t) (q : First base x y)
    (pub : Public s x) : Quic.ExpandLabel.ARM64.Public t y := by
  obtain ⟨sp,c,_,v⟩ := pub
  have same : pointers base s = pointers base x := by simp only [pointers,inner,c,sp]
  rw [wordRead,wordRead] at v
  have roleEq : role (pointers base s) s.mem.read8 = role (pointers base x) x.mem.read8 := v
  refine ⟨by rw [r.sp,q.sp,inner,inner,sp],?_,r.link.trans q.link.symm⟩
  rw [r.params,q.params,expand,expand,source,source,roleEq,same]

theorem First.finish (r : First base s t) (e : Entry base s) (g : Grants os base s)
    {log} (h : Quic.ExpandLabel.ARM64.Returned os (expandPC base) t log u) :
    Middle base s u := by
  obtain ⟨⟨x,y,_,_,_,exit,_⟩,stable⟩ := h
  obtain ⟨sp,pc,live,_,regs,post⟩ := exit
  have rights := r.entry e g
  rw [Quic.ExpandLabel.ARM64.bottom,r.sp,r.params] at post
  have owner : reg u 19 = reg t 19 := regs 0
  refine ⟨⟨sp.trans r.sp,live,owner.trans r.owner,r.keep.trans stable.keep,?_,?_⟩,
    pc.trans r.link,stage e.inputs e.update r.frame (smaller e) post⟩
  · intro i hi
    have safe : Quic.ExpandLabel.ARM64.free t (offset (stack s) i) := by
      unfold Quic.ExpandLabel.ARM64.free Quic.ExpandLabel.ARM64.stackFree within
      rw [r.sp,r.addr,r.len,slotNat e hi,innerNat e]
      have := e.room
      omega
    exact (stable.clearRead rights safe).trans (r.slots i hi)
  · intro a ha
    exact (stable.clearRead rights (r.apart e ha)).trans (r.cells a ha)

theorem firstPairCall {x y : State} (e : Entry base s) (f : Entry base x)
    (g : Grants os base s) (j : Grants os base x) (pub : Public s x)
    (r : First base s t) (q : First base x y) :
    ∃ log u v, Update os base t u log ∧ Update os base y v log ∧ Middle base s u ∧ Middle base x v := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,u,v,w,z⟩ := Quic.ExpandLabel.ARM64.pairTo os (expandPC base) t y l m (r.visible q pub)
  exact ⟨log,u,v,⟨l,w.1⟩,⟨m,z.1⟩,r.finish e g w,q.finish f j z⟩

end Quic.NextRxKeys.ARM64
