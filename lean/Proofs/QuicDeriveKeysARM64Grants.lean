import Proofs.QuicDeriveKeysARM64Resident
namespace Quic.DeriveKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base a p : Address} {s t u v : State} {os : OS} {k : Part} {done : List UInt8}

open Quic.MessageHash.ARM64 (writable)

theorem Ready.entry (r : Ready base s t k done) (e : Entry base s)
    (g : Grants os base s) : Quic.ExpandLabel.ARM64.Entry os (expandPC base) t := by
  have b := g.loaded t.mem r.keep.perm r.cells
  have read {a : Address} {n : Nat} (grant : Readable s.mem a n) : Readable t.mem a n :=
    fun i j fit => r.keep.readable _ _ (grant i j fit)
  have src : Quic.ExpandLabel.ARM64.reg t 0 = reg s 0 := congrArg Quic.ExpandLabel.Args.secret r.params
  have lab : Quic.ExpandLabel.ARM64.reg t 1 = atByte (base+4782) k.literal :=
    congrArg Quic.ExpandLabel.Args.label r.params
  have size : Quic.ExpandLabel.ARM64.reg t 2 = BitVec.ofNat 64 k.label.length :=
    congrArg Quic.ExpandLabel.Args.labelLen r.params
  have cnt : Quic.ExpandLabel.ARM64.reg t 4 = 0 := congrArg Quic.ExpandLabel.Args.contextLen r.params
  have lo : t.sp-1408 = bottom s := r.low
  refine ⟨r.pc,r.live,?_,?_,?_,?_,?_,?_,?_,b.codeEnd,b.code,
    fun i hi => r.apart e (b.codeFree i hi),b.copyExtent,b.copyLoaded,
    fun i hi => r.apart e (b.copyFree i hi),?_,?_,b.shaExtent,b.shaLoaded,
    fun p hp => r.apart e (b.shaFree p hp),?_⟩
  · simpa [State.spAligned,r.sp] using e.innerAligned
  · rw [r.sp,stackNat e];have := e.room;omega
  · rw [r.low,r.params]; exact e.inputs.narrow (by decide) k
  · rw [src];exact read g.secretRead
  · rw [lab,size,show (BitVec.ofNat 64 k.label.length).toNat = k.label.length by cases k <;> decide]
    exact read (g.labelRead k)
  · rw [cnt]
    intro i j fit
    change i+j ≤ 0 at fit
    have : j = 0 := by omega
    subst j
    rfl
  · rw [r.addr,r.len]
    intro a ha
    rw [writable r.keep]
    exact g.outputWrite _ (outputPart e ha)
  · rw [lo];exact read g.stackRead
  · rw [lo]
    intro i j fit
    rw [writable r.keep]
    exact g.stackWrite i j fit
  · intro body hb
    obtain ⟨fit,loaded,sep⟩ := b.crypto body hb
    exact ⟨fit,loaded,fun i hi => r.apart e (sep i hi)⟩

theorem Ready.visible (r : Ready base s t k done) {x y : State} {other}
    (q : Ready base x y k other) (pub : Public s x) :
    Quic.ExpandLabel.ARM64.Public t y := by
  unfold Quic.ExpandLabel.ARM64.Public
  rw [r.sp,q.sp,r.params,q.params,stack,stack,pub.1,pointers,pointers,pub.2.1,pub.2.2.1]
  exact ⟨rfl,rfl,r.link.trans q.link.symm⟩

def next (base : Address) (s : State) (done : List UInt8) (k : Part) :=
  done ++ derive (secret (pointers base s) s.mem.read8) k

theorem Ready.finish (r : Ready base s t k done) (e : Entry base s)
    (g : Grants os base s) (atPos : done.length = k.start)
    {log} (h : Quic.ExpandLabel.ARM64.Returned os (expandPC base) t log u) :
    Returned base s u k (next base s done k) := by
  obtain ⟨⟨x,y,_,_,_,exit,_⟩,stable⟩ := h
  obtain ⟨sp,pc,live,ret,regs,post⟩ := exit
  have rights := r.entry e g
  rw [r.addr,r.len] at ret
  rw [r.low,r.params] at post
  have src : reg u 19 = reg t 19 := regs 0
  have dst : reg u 20 = reg t 20 := regs 1
  refine ⟨⟨sp.trans r.sp,live,r.keep.trans stable.keep,?_,?_,
    r.progress.expand e.inputs e.labels (by decide) k atPos post⟩,
    ⟨src.trans r.src,dst.trans r.dst⟩,pc.trans r.link,ret⟩
  · intro i hi
    let a := offset (stack s) i
    have pos : a.toNat = s.sp.toNat-96+i := slotNat e hi
    have room := e.room
    have safe : Quic.ExpandLabel.ARM64.free t a := by
      unfold Quic.ExpandLabel.ARM64.free Quic.ExpandLabel.ARM64.stackFree
      rw [r.sp,stackNat e,r.addr,r.len]
      refine ⟨.inr (by omega),?_⟩
      intro bad
      exact e.inputs.output.apart a (outputPart e bad) (by
        unfold within
        rw [bottomNat e]
        omega)
    exact (stable.clearRead rights safe).trans (r.slots i hi)
  · intro a ha
    exact (stable.clearRead rights (r.apart e ha)).trans (r.cells a ha)

theorem pair {x y : State} {other} (e : Entry base s) (f : Entry base x)
    (g : Grants os base s) (j : Grants os base x) (pub : Public s x)
    (r : Ready base s t k done) (q : Ready base x y k other)
    (a : done.length = k.start) (b : other.length = k.start) :
    ∃ log u v, Call os base t u log ∧ Call os base y v log ∧
      Returned base s u k (next base s done k) ∧ Returned base x v k (next base x other k) := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,u,v,w,z⟩ := Quic.ExpandLabel.ARM64.pairTo os (expandPC base) t y l m (r.visible q pub)
  exact ⟨log,u,v,⟨l,w.1⟩,⟨m,z.1⟩,r.finish e g a w,q.finish f j b z⟩

end Quic.DeriveKeys.ARM64
