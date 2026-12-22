import Proofs.QuicDeriveSecretARM64Setup
namespace Quic.DeriveSecret.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset region addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {base delta a p : Address} {s t u : State} {os : OS}

open Quic.MessageHash.ARM64 (writable)
open Quic.ExpandLabel.ARM64 (Readable)
variable {v : State}

theorem Ready.low (r : Ready base s t u) : Quic.ExpandLabel.ARM64.bottom u = bottom s := by
  rw [Quic.ExpandLabel.ARM64.bottom,r.sp]
  unfold stack bottom
  bv_omega

theorem Ready.clear (r : Ready base s t u) (e : Entry base delta s)
    (a : Address) (outside : free s a) (dst : ¬within (reg s 3) 32 a) :
    Quic.ExpandLabel.ARM64.free u a := by
  have addr : Quic.ExpandLabel.ARM64.reg u 6 = reg s 3 := congrArg Quic.ExpandLabel.Args.dst r.args
  have len : Quic.ExpandLabel.ARM64.reg u 5 = 32 := congrArg Quic.ExpandLabel.Args.length r.args
  refine ⟨?_,by rw [addr,len];exact dst⟩
  unfold Quic.ExpandLabel.ARM64.stackFree
  rw [r.sp,stackNat e]
  unfold free at outside
  omega

theorem Ready.entry (r : Ready base s t u) (e : Entry base delta s) (g : Grants os base s)
    (h : Resumed base s t) : Quic.ExpandLabel.ARM64.Entry os (expandPC base) u := by
  have b := g.loaded t.mem h.keep.perm (h.cell e)
  have use {a : Address} (c : Quic.DeriveSecret.ARM64.clear s a) := r.clear e a c.1 c.2.2
  have read {a : Address} {n : Nat} (grant : Readable s.mem a n) : Readable u.mem a n := by
    rw [r.mem]
    exact fun i k fit => h.keep.readable _ _ (grant i k fit)
  have secret : Quic.ExpandLabel.ARM64.reg u 0 = reg s 0 := congrArg Quic.ExpandLabel.Args.secret r.args
  have label : Quic.ExpandLabel.ARM64.reg u 1 = reg s 1 := congrArg Quic.ExpandLabel.Args.label r.args
  have size : Quic.ExpandLabel.ARM64.reg u 2 = reg s 2 := congrArg Quic.ExpandLabel.Args.labelLen r.args
  have ctx : Quic.ExpandLabel.ARM64.reg u 3 = tls s + 616 := congrArg Quic.ExpandLabel.Args.context r.args
  have cnt : Quic.ExpandLabel.ARM64.reg u 4 = 32 := congrArg Quic.ExpandLabel.Args.contextLen r.args
  have len : Quic.ExpandLabel.ARM64.reg u 5 = 32 := congrArg Quic.ExpandLabel.Args.length r.args
  have addr : Quic.ExpandLabel.ARM64.reg u 6 = reg s 3 := congrArg Quic.ExpandLabel.Args.dst r.args
  have lo : u.sp-1408 = bottom s := r.low
  refine ⟨r.pc,r.live,?_,?_,?_,?_,?_,?_,?_,b.codeEnd,?_,fun i hi => use (b.codeFree i hi),
    b.copyExtent,?_,fun i hi => use (b.copyFree i hi),?_,?_,b.shaExtent,?_,
    fun a ha => use (b.shaFree a ha),?_⟩
  · simpa [State.spAligned,r.sp,seed] using e.hash.aligned
  · rw [r.sp,stackNat e];have := e.room;omega
  · rw [r.low,r.args];exact narrow e.inputs (by decide)
  · rw [secret];exact read g.secretRead
  · rw [label,size];exact read g.labelRead
  · rw [ctx,cnt];exact read g.digestRead
  · rw [addr,len,r.mem]
    intro a ha
    rw [writable h.keep]
    exact g.outputWrite a ha
  · rw [r.mem];exact b.code
  · rw [r.mem];exact b.copyLoaded
  · rw [lo];exact read g.stackRead
  · rw [lo,r.mem]
    intro i k fit
    rw [writable h.keep]
    exact g.stackWrite i k fit
  · rw [r.mem];exact b.shaLoaded
  · rw [r.mem]
    intro body hb
    obtain ⟨fit,loaded,sep⟩ := b.crypto body hb
    exact ⟨fit,loaded,fun i hi => use (sep i hi)⟩

theorem Ready.visible (r : Ready base s t u) {x y z : State} (q : Ready base x y z)
    (pub : Public s x) : Quic.ExpandLabel.ARM64.Public u z := by
  unfold Quic.ExpandLabel.ARM64.Public
  rw [r.sp,q.sp,r.args,q.args,pub.2.2.2.2,stack,stack,pub.1]
  exact ⟨rfl,rfl,r.link.trans q.link.symm⟩

end Quic.DeriveSecret.ARM64
